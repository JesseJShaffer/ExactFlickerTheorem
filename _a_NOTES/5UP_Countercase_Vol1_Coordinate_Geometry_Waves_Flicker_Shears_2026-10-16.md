# 5UP–MUR–Space / 5iBER — Goldbach Counter-Case Architecture

**Volume I: Foundational Coordinate Geometry, Modular Signatures, the Factorial Lighthouse, Modular Waves, Flicker, and Affine Shears (Sections 1–6)**


**Document ID:** 5UP\_Countercase\_Vol1\_Coordinate\_Geometry\_Waves\_Flicker\_Shears\_2026-10-16.md  
**Date:** October 16, 2026 (America/Phoenix)  
**Kernel Baseline:** [FiberSpace-Oct16\_V71c3c](https://drive.google.com/drive/folders/1-4zFNbYdZm8HtWWE_X1q7HyF4GEFcM2B) / [FiberSpace-Oct15\_v70](https://drive.google.com/drive/folders/173TJwBjKsVRbg3BK0uIM-kd_ujltsn8H) (leanprover/lean4:v4.35.0-rc3)  
**Mathematical Mandate:** 100% Exact Integer Arithmetic in $\\mathbb\{N\}$ and $\\mathbb\{Z\}$. Zero transcendental approximations ($\\ln, \\log\_p$), zero unproven density averages, zero sorry, and zero custom axiom.

## **1. The Unit Procession and Its Evolution to 5UP and 5iBER Space**

### **1.1 The Canonical Unit Procession State (UnitProgression.lean / U02)**

Classical additive number theory treats positive integers $n \\in \\mathbb\{N\}$ as unstructured points on a one-dimensional ray and treats prime numbers as an erratic subset filtered out by sieve inequalities. In the **Unit Procession** ([UnitProgression.lean](https://drive.google.com/file/d/1wrTpAcirCwkbkAmVFu5UIQf6Y4P8JFu-/view)), every integer $n \\ge 2$ is elevated to a structured multiplicative-additive state determined by its least prime factor (first owner) and exact integer cofactor:


$$ U(n) := \\bigl(n,\\ Z\_\{\\mathrm\{inv\}\}(n),\\ Y\_\{\\mathrm\{inv\}\}(n)\\bigr) = \\left(n,\\ \\operatorname\{LPF\}(n),\\ \\frac\{n\}\{\\operatorname\{LPF\}(n)\}\\right), $$


where:


- **Structural Owner Axis ($Z\_\{\\mathrm\{inv\}\}(n) := \\operatorname\{Nat.minFac\}(n) = \\operatorname\{LPF\}(n)$):** The unique smallest prime divisor striking $n$.

- **Cofactor Procession Axis ($Y\_\{\\mathrm\{inv\}\}(n) := n / \\operatorname\{LPF\}(n)$):** The exact integer quotient remaining after dividing out the first prime strike.

#### Theorem 1.1 (The Unit-Cofactor Primality Bridge — UnitProgression.isUnit\_inv\_iff\_prime / U02)

For every integer $n \\ge 2$, define the unit-cofactor predicate $\\operatorname\{isUnit\_inv\}(n) :\\iff Y\_\{\\mathrm\{inv\}\}(n) = 1$. Then:


$$ \\forall n \\ge 2,\\qquad \\operatorname\{isUnit\_inv\}(n) \\iff \\frac\{n\}\{\\operatorname\{LPF\}(n)\} = 1 \\iff \\operatorname\{LPF\}(n) = n \\iff \\operatorname\{Prime\}(n). $$


*Proof (matching UnitProgression.lean lines 29–40):*


1. ($\\Rightarrow$) Suppose $n / \\operatorname\{minFac\}(n) = 1$. Since $\\operatorname\{minFac\}(n) \\mid n$ (Nat.minFac\_dvd n), exact integer division (Nat.eq\_of\_dvd\_of\_div\_eq\_one) gives $\\operatorname\{minFac\}(n) = n$. Together with $n \\ge 2$, Nat.prime\_def\_minFac yields $\\operatorname\{Nat.Prime\}(n)$.

2. ($\\Leftarrow$) Conversely, if $\\operatorname\{Nat.Prime\}(n)$, then $\\operatorname\{minFac\}(n) = n$ (hPrime.minFac\_eq) and $n \> 0$, so $n / \\operatorname\{minFac\}(n) = n / n = 1$ (Nat.div\_self). $\\square$


Consequently, the prime numbers are not a "random residue" left behind after sieving—they are the **exact geometric hyperplane $Y\_\{\\mathrm\{inv\}\}(n) = 1$** where the first prime strike exhausts the integer's entire magnitude ($n = p \\cdot 1$), whereas every composite integer $n \\ge 4$ lies on an interior cofactor fiber $Y\_\{\\mathrm\{inv\}\}(n) = \\ell \\ge \\operatorname\{LPF\}(n) \\ge 2$, forcing the square-frontier inequality:


$$ \\operatorname\{Composite\}(n) \\quad\\Longleftrightarrow\\quad n \\ge 4 \\land \\operatorname\{LPF\}(n)^2 \\le n \\quad (\\texttt\{endpointOwnerState\_owner\_sq\_le\_self\}). $$

### **1.2 Reflection Geometry and the Physical Midpoint-Radius Carrier ($\\Phi\_M$)**

To study Goldbach partitions $E = L + U$ for an even target $E = 2M \\ge 6$ (with midpoint $M = E/2 \\ge 3$), the Unit Procession reflects the candidate space $\\operatorname\{candidateSpace\}(M) = \[2, M\]$ about $M$. Setting $L\_R := M - R$ and $U\_R := M + R = 2M - L\_R$, the sum invariant $L\_R + U\_R = 2M$ holds identically for every radius $R \\in \[0, M-2\]$.


Because $E = 2M \\ge 6$, any prime pair $(p, q)$ summing to $2M$ with $p \\le q$ must consist of **odd primes** $3 \\le p \\le M \\le q \\le 2M - 3$ (since $2 + (2M - 2) = 2M$ has $2M - 2$ even and $\> 2$, hence composite for all $M \\ge 3$). Enforcing oddness of $L\_R = M - R$ and $U\_R = M + R$ restricts the radius $R$ to the **parity-correct physical midpoint-radius carrier** (Core/Physical\_Domain/LPFMidpointParitySpace.lean, v56PhysicalOffsets M, U03):


$$ \\Phi\_M := \\bigl\{ R \\in \\mathbb\{N\} : 0 \\le R \\le M - 3 ;\\land; R \\bmod 2 \\ne M \\bmod 2 \\bigr\}. $$


| **Coordinate / Carrier** | **Symbol** | **Native Lean 4 Declaration** | **Exact Arithmetic Specification** |
| - | - | - | - |
| **Target Midpoint** | $M$ | M : ℕ (3 ≤ M) | Even target $E = 2M \\ge 6$ |
| **Physical Radius Carrier** | $\\Phi\_M$ (or $\\mathcal\{R\}\_M$) | v56PhysicalOffsets M | $\{R \\in \[0, M-3\] : R \\not\\equiv M \\pmod 2\}$, cardinality $\\lfloor (M-1)/2 \\rfloor$ |
| **Lower Endpoint** | $L\_R$ | v58Lower M R | $L\_R = M - R \\in \[3, M\]$, $L\_R \\equiv 1 \\pmod 2$ |
| **Upper Endpoint** | $U\_R$ | v58Upper M R | $U\_R = M + R \\in \[M, 2M - 3\]$, $U\_R \\equiv 1 \\pmod 2$ |
| **Reflected Lower Candidate Set** | $\\mathcal\{X\}\_M$ | oddLowerCandidates M | $\{L \\in \[3, M\] : L \\equiv 1 \\pmod 2\}$, bijective with $\\Phi\_M$ via $R \\mapsto M - R$ |
| **Parabola Norm** | $C\_M(R)$ | v69ParabolaProduct M R | $C\_M(R) = L\_R U\_R = (M - R)(M + R) = M^2 - R^2$ |
| **Goldbach Witness Radius Set** | $\\mathcal\{G\}\_M$ | v56WitnessOffsets M | $\{R \\in \\Phi\_M : \\operatorname\{Prime\}(L\_R) \\land \\operatorname\{Prime\}(U\_R)\}$ |
| **Unit-Procession Goldbach Set** | $G(M)$ | (UnitProgression.goldbachSet M).card | Cardinality equals $\\vert\{\}\\mathcal\{G\}\_M\\vert\{\}$ for all $M \\ge 3$ (witness\_card\_eq\_goldbach\_card) |

#### Theorem 1.2 (Parabola & Secant-Chord Identities — [TrackBC\_V69AParabolaOmegaAndSquareHorizon.lean](https://drive.google.com/file/d/1mz5X2-4ZuH1J8M8dMDOOJ4M7kRHYwOHJ/view) / U04)

For any midpoint $M \\ge 3$ and physical radii $R, R\_1, R\_2 \\in \\Phi\_M$ with $R\_1 \\le R\_2$:


1. **Parabola Identity (v69\_parabola\_product\_eq\_sq\_sub):** $$ C\_M(R) + R^2 = L\_R U\_R + R^2 = M^2. $$

2. **Cross-Radius Secant-Chord Identity (v69\_parabola\_secant\_chord):** $$ C\_M(R\_1) - C\_M(R\_2) = (R\_2 - R\_1)(R\_1 + R\_2). $$

3. **Intra-Ray Cofactor Secant Identity (v69\_cofactor\_secant\_chord):** Along a prime-owner ray $U\_\{R\_i\} = q k\_i$ ($R\_i = q k\_i - M$) with $k\_1 \\le k\_2$: $$ C\_M(q k\_1 - M) - C\_M(q k\_2 - M) = q(k\_2 - k\_1)\\bigl(q(k\_1 + k\_2) - 2M\\bigr). $$

4. **Target-Advance Secant Step (v69\_retained\_source\_secant\_step):** Retaining a fixed lower candidate $L = M - R = (M+1) - (R+1)$ across $M \\mapsto M + 1$ ($E \\mapsto E + 2$) increments the parabola product by exactly $2L$: $$ C\_\{M+1\}(R + 1) = C\_M(R) + 2 L\_R. $$

### **1.3 Evolution from 5UP to 5iBER Space**

As formalized in the [ProjectReview Syntheses Parts I–III](https://drive.google.com/drive/folders/1On447IXbZv4N-ZTT3ZVwycc41-1H3rBm) (PR-001-011, PR-055-001–008) and [TrackBC\_V70AANativeDualOwnerSpecies.lean](https://drive.google.com/file/d/1aKnXtKuVqwj6As-2UJXbyeHKYy5H5lRi/view), the coordinate architecture evolved through three precision stages:


1. **Stage I — 3D Unit Procession $(n, \\operatorname\{LPF\}(n), n/\\operatorname\{LPF\}(n))$:** Captures the first prime strike and least-prime-factor ownership, sufficient to separate primes ($Y\_\{\\mathrm\{inv\}\} = 1$) from composites ($Y\_\{\\mathrm\{inv\}\} \\ge \\operatorname\{LPF\}$), but discards all secondary strikes inside the cofactor $Y\_\{\\mathrm\{inv\}\}(n)$.

2. **Stage II — 5UP Dual-Owner & Multiplicity Space (TrackBC\_V70AA):** Tracks five exact arithmetic coordinates on every endpoint $x \\in \{L\_R, U\_R\}$: $$ \\mathbf\{5UP\}(x) := \\bigl(x,\\ \\operatorname\{LPF\}(x),\\ \\operatorname\{GPF\}(x),\\ \\omega(x),\\ \\Omega(x)\\bigr), $$ where $\\operatorname\{LPF\}(x) = \\operatorname\{Nat.minFac\}(x)$ is the least prime factor, $\\operatorname\{GPF\}(x) = \\operatorname\{nativeGreatestPrimeFactor\}(x)$ is the greatest prime factor, $\\omega(x) = \\operatorname\{omega5UP\}(x)$ is the number of distinct prime factors, and $\\Omega(x) = \\operatorname\{bigOmega5UP\}(x)$ is the total prime-factor multiplicity.

3. **Stage III — 5iBER Typed Relational Fiber Space (TrackF\_ExactSpecies & V71-A–C3c):** Adjoins the **complete prime-labelled PrimeEX exponent profile** $\\operatorname\{exponentProfile5UP\}(x) = \{(p, v\_p(x)) : p \\in \\operatorname\{nativePrimeSupport\}(x)\}$ and partitions the midpoint space into four strictly typed relational carriers so that full-candidate operations and prime-source operations are never conflated:

   - **All-Odd Physical Carrier ($\\Phi\_M$):** v56PhysicalOffsets M, containing all parity-correct radii $R$.

   - **Lower-Prime Candidate Fiber ($C\_M$):** v70FixedMidpointLowerPrimeFiber M $= \{R \\in \\Phi\_M : \\operatorname\{Prime\}(L\_R)\}$ (the OMC strict prime-source complement space).

   - **Prefix-Safe Source Carrier ($S(M,z)$):** v65cBaseSafe M z $= \{R \\in C\_M : \\forall q \\le z\\text\{ prime\},\\ q \< U\_R \\implies q \\nmid U\_R\}$.

   - **Shield-Aligned Bi-Rough Shell ($Q^\*(M,z)$):** v69ShieldedBiRoughShell M z, where both $L\_R$ and $U\_R$ are cleared of proper prime divisors $\\le z$ and satisfy the resonant target-divisor alignment guard.

## **2. The Modular Signature — Full Euclidean, Affine Scale, and Prime Forms**

### **2.1 The Full Euclidean Modular Signature (U01)**

For any integer $n \\in \\mathbb\{N\}$ and any positive modulus $d \\ge 1$, Euclidean division produces a unique quotient-remainder pair:


$$ \\operatorname\{Sig\}\_d(n) := \\bigl(d,\\ Q\_d(n),\\ r\_d(n)\\bigr) = \\left(d,\\ \\left\\lfloor \\frac\{n\}\{d\} \\right\\rfloor,\\ n \\bmod d\\right), \\qquad n = d \\cdot Q\_d(n) + r\_d(n), \\quad 0 \\le r\_d(n) \< d. $$


Evaluating $\\operatorname\{Sig\}\_d(n)$ across a sequence of moduli $d \\in \\mathcal\{D\}$ defines the **Full Modular Signature** of $n$. Unlike standard congruence arithmetic $\\mathbb\{Z\}/d\\mathbb\{Z\}$ (which discards $Q\_d(n)$ and therefore loses the physical location of $n$), the 5UP Full Modular Signature retains both the **Quotient Frame $Q\_d(n)$** and the **Residue Phase $r\_d(n)$**.

#### Theorem 2.1 (Exact Multiplicative Carry Law for Modular Signatures — U01 / PR-055-001)

For any integers $a, n \\ge 0$ and modulus $d \\ge 1$, the Euclidean signature of the product $a \\cdot n$ is given without approximation by:


$$ Q\_d(a n) = a,Q\_d(n) + \\left\\lfloor \\frac\{a,r\_d(n)\}\{d\} \\right\\rfloor, \\qquad r\_d(a n) = \\bigl(a,r\_d(n)\\bigr) \\bmod d. $$


*Proof:* Substitute $n = d Q\_d(n) + r\_d(n)$ into $a n$:


$$ a n = d\\bigl(a Q\_d(n)\\bigr) + a r\_d(n) = d\\left(a Q\_d(n) + \\left\\lfloor \\frac\{a r\_d(n)\}\{d\} \\right\\rfloor\\right) + \\bigl((a r\_d(n)) \\bmod d\\bigr). $$


Since $0 \\le (a r\_d(n)) \\bmod d \< d$, uniqueness of Euclidean division yields the stated quotient and remainder. $\\square$

### **2.2 Recursive Quotient Procession and Affine Scale Depth (S02-05)**

As audited in the [KernelReview Architecture & Dependency Map](https://drive.google.com/file/d/1mxYq_nNW-ai7Yz0tTjICD6sco82zC9Dr/view) (Core/Scale\_and\_Residue/AffineScaleCore.lean through AffineExponentOrder.lean), iterating Euclidean division against a base $B \\ge 2$ yields the **Recursive Quotient Procession**:


$$ Q^\{(0)\}(n) = n, \\qquad Q^\{(k+1)\}(n) = \\left\\lfloor \\frac\{Q^\{(k)\}(n)\}\{B\} \\right\\rfloor, \\qquad r^\{(k)\}(n) = Q^\{(k)\}(n) \\bmod B. $$


This induces the affine scale decomposition $N = M \\cdot B^e + C$ (AffinePoint), governed by two exact predicates:


1. **Zero-Residual Prefix (ZeroResidualPrefix B e X):** Every recursive remainder $r^\{(k)\}(X) = 0$ for $0 \\le k \< e$, which holds if and only if $B^e \\mid X$.

2. **Exact Scale Depth (HasExactScaleDepth B e X):** $$ \\operatorname\{HasExactScaleDepth\}(B, e, X) \\iff B^e \\mid X ;\\land; \\neg(B^\{e+1\} \\mid X). $$


When $B = p$ is prime, HasExactScaleDepth p e X is the exact $p$-adic valuation $v\_p(X) = e$ (nativeExponentValue X p = e), classifying primes relative to an affine point $(M, B, e, C)$ into three disjoint regimes (PrimeRegime in AffineScaleRegimes.lean):


- baseLocked: $p \\mid B$ (locked to the scale base);

- coreLocked: $p \\nmid B \\land p \\mid C$ (dividing the affine offset $C$);

- exponentOrbit: $p \\nmid B \\land p \\nmid C$ (executing a periodic multiplicative orbit $B^e \\bmod p$ as $e$ varies).

### **2.3 The Prime Modular Signature and the 8-Stage PrimeEX Architecture (PEX1–PEX8)**

Restricting the modulus $d$ to prime powers $p^a$ ($p$ prime, $a \\ge 1$) produces the **Prime Modular Signature** and the **PrimeEX (Prime Exponential Depth)** coordinate system (TrackF/ExactSpecies/Core.lean, TrackBC\_V70ACPrimeEXWaveLayers.lean, and TrackA\_V71C3cPrimeEXFactorizationBridge.lean).


Define the **exact strike indicator** for any divisor $d \\ge 2$ and coordinate $x \\ge 1$:


$$ \\delta(d, x) := \\begin\{cases\} 1, & \\text\{if \} d \\mid x \\text\{ (i.e., \} r\_d(x) = 0\\text\{)\}, \\ 0, & \\text\{if \} d \\nmid x \\text\{ (i.e., \} r\_d(x) \\ne 0\\text\{)\}. \\end\{cases\} $$


Evaluated across the 2D prime-power grid $(p, a)$ ($p$ prime, $a \\ge 1$), the strikes at $x \\ge 2$ decompose orthogonally into horizontal first strikes and vertical PrimeEX chains:


1. **Supported Prime Set (nativePrimeSupport x):** $$ S(x) := \{p \\text\{ prime\} : p \\mid x\} = \\texttt\{x.primeFactors\}. $$

2. **Horizontal First-Strike Count — Little Omega (omega5UP x):** $$ \\omega(x) := \\vert\{\}S(x)\\vert\{\} = \\sum\_\{p \\text\{ prime\}\} \\delta(p^1, x). $$

3. **Vertical PrimeEX Valuation (nativeExponentValue x p):** Because $p^\{a+1\} \\mid x \\implies p^a \\mid x$ (v70\_prime\_power\_layer\_nested), the prime powers of $p$ striking $x$ form an unbroken vertical chain of length $v\_p(x)$: $$ v\_p(x) := \\sum\_\{a=1\}^\{\\infty\} \\delta(p^a, x) = \\texttt\{x.factorization p\}, $$ certified natively by v70\_native\_primeex\_certifies\_exact\_depth: $p^\{v\_p(x)\} \\mid x \\land \\neg(p^\{v\_p(x)+1\} \\mid x)$.

4. **Total Strike Multiplicity — Big Omega (bigOmega5UP x):** $$ \\Omega(x) := \\sum\_\{p \\in S(x)\} v\_p(x) = \\sum\_\{p \\text\{ prime\}\} \\sum\_\{a \\ge 1\} \\delta(p^a, x). $$

5. **PrimeEX Defect / Exponent Excess (exponentExcess5UP x):** Isolates the exact count of higher-power strikes ($a \\ge 2$) discarded by $\\omega(x)$: $$ \\Delta\_\{\\mathrm\{EX\}\}(x) := \\Omega(x) - \\omega(x) = \\sum\_\{p \\in S(x)\} \\bigl(v\_p(x) - 1\\bigr) = \\sum\_\{p \\text\{ prime\}\} \\sum\_\{a \\ge 2\} \\delta(p^a, x). $$ Every integer $x \\ge 1$ satisfies the exact orthogonal decomposition (bigOmega5UP\_eq\_omega5UP\_add\_exponentExcess5UP): $$ \\Omega(x) = \\omega(x) + \\Delta\_\{\\mathrm\{EX\}\}(x), $$ and $x$ is squarefree if and only if $\\Delta\_\{\\mathrm\{EX\}\}(x) = 0$.


Across the historical corpus ([ProjectReview Synthesis Part III](https://drive.google.com/file/d/1FZnlYfT40IpZA_D0s7ic6yEmh3JDZ6s0/view), PR-065-029–031), the eight-stage **PrimeEX (PEX1–PEX8)** coordinate hierarchy organizes every composite strike into:


| **PrimeEX Stage** | **Coordinate / Structure** | **Exact Mathematical Role** |
| - | - | - |
| **PEX1** | Base Prime Support $S(x)$ & $\\omega(x)$ | Identifies distinct prime factors $p \\mid x$ (nativePrimeSupport x) |
| **PEX2** | Valuation Profile $E(x) = \{(p, v\_p(x))\}$ | Records exact vertical depth $v\_p(x)$ (exponentProfile5UP x) |
| **PEX3** | Unlabelled Exponent Histogram $h(x) = (h\_1, h\_2, \\dots)$ | Counts primes at each depth $a$: $h\_a(x) = \#\{p \\in S(x) : v\_p(x) = a\}$ (v71NativeShapeCount x a) |
| **PEX4** | Orthogonal Multiplicity Split $\\Omega(x) = \\omega(x) + \\Delta\_\{\\mathrm\{EX\}\}(x)$ | Separates first-strike coverage $\\omega(x)$ from vertical PrimeEX defect $\\Delta\_\{\\mathrm\{EX\}\}(x)$ |
| **PEX5** | Dual Boundary Owners $(\\operatorname\{LPF\}(x), \\operatorname\{GPF\}(x))$ | Anchors the smallest and largest prime factors (v70NativeDualOwnerDepthFiber) |
| **PEX6** | Normalized Cofactor Extension $x = p^a \\cdot c$ ($p \\nmid c$) | Unconditional histogram increment $h\_j(p^a c) = h\_j(c) + \\mathbf\{1\}\_\{a=j\>0\}$ (v71\_c3c\_native\_shape\_increment) |
| **PEX7** | Nested Physical Power Layers $\\mathcal\{L\}\_\{M,p,a\}$ | Decomposes upper strikes into exact depth layers $\\mathcal\{L\}*\{M,p,a\} \\setminus \\mathcal\{L\}*\{M,p,a+1\}$ (TrackBC\_V70AC) |
| **PEX8** | Pure-Integer Condition of Existence $x = \\prod p^\{v\_p(x)\}$ | Enforces mandatory cofactor existence and the logarithm-free horizon bound $b^\{\\Omega(x)\} \\le x$ |

## **3. The Factorial 'Lighthouse' and Primorial Anchoring**

### **3.1 The Three Anchor Period Scales: Primorial ($P\_n\#$), LCM ($L\_n$), and Factorial ($n!$)**

In modular sieve geometry, waves generated by primes $p \\le n$ oscillate with individual periods $p$ (for first strikes) and $p^a$ (for PrimeEX depth-$a$ strikes). To anchor phase coordinates across all primes simultaneously without phase drift, the 5UP kernel defines three nested period scales (FactorialBracketIdentity.lean, PrimorialAnchoring.lean, U10):


1. **The Primorial Anchor ($P\_n\#$):** The product of all primes $p \\le n$: $$ P\_n\# := \\prod\_\{\\substack\{p \\le n \\ p \\text\{ prime\}\}\} p = \\prod\_\{p \\le n\} p^1. $$ $P\_n\#$ is the exact least common period of all **horizontal first-strike waves** $\\delta(p, x)$ for primes $p \\le n$.

2. **The Prime-Power LCM Anchor ($L\_n$):** The least common multiple of $\{1, 2, \\dots, n\}$: $$ L\_n := \\operatorname\{lcm\}(1, 2, \\dots, n) = \\prod\_\{\\substack\{p \\le n \\ p \\text\{ prime\}\}\} p^\{\\lfloor \\log\_p n \\rfloor\} = \\prod\_\{\\substack\{p \\le n \\ p^a \\le n \\text\{ max\}\}\} p^a. $$ $L\_n$ is the exact least common period of all **PrimeEX prime-power waves** $\\delta(p^a, x)$ whose prime power satisfies $p^a \\le n$.

3. **The Factorial Lighthouse ($F\_n := n!$):** The product of all integers $1 \\le m \\le n$: $$ F\_n := n! = \\prod\_\{m=1\}^\{n\} m = \\prod\_\{\\substack\{p \\le n \\ p \\text\{ prime\}\}\} p^\{v\_p(n!)\}, \\qquad v\_p(n!) = \\sum\_\{k \\ge 1\} \\left\\lfloor \\frac\{n\}\{p^k\} \\right\\rfloor \\quad (\\text\{Legendre's Formula\}). $$

#### Theorem 3.1 (Primorial–LCM–Factorial Divisibility & Exponential Slack Factorization — U10 / PR-061-094)

For every integer $n \\ge 1$, the three anchor scales form a strict divisibility chain:


$$ P\_n\# ;\\Big|; L\_n ;\\Big|; n!, $$


and the factorial factors exactly into the squarefree primorial base $P\_n\#$ times the **PrimeEX Factorial Slack Quotient** $\\Gamma\_n$:


$$ n! = \\Gamma\_n \\cdot P\_n\#, \\qquad \\Gamma\_n := \\prod\_\{\\substack\{p \\le n \\ p \\text\{ prime\}\}\} p^\{v\_p(n!) - 1\} \\in \\mathbb\{N\}\_\{\\ge 1\}. $$


*Proof:* For every prime $p \\le n$, $1 \\le \\lfloor \\log\_p n \\rfloor \\le \\sum\_\{k \\ge 1\} \\lfloor n/p^k \\rfloor = v\_p(n!)$ because the $k=1$ summand satisfies $\\lfloor n/p \\rfloor \\ge 1$ and $p^\{\\lfloor \\log\_p n \\rfloor\} \\le n \\implies \\lfloor n/p^k \\rfloor \\ge 1$ for all $1 \\le k \\le \\lfloor \\log\_p n \\rfloor$. Comparing $p$-adic valuations across all primes establishes $P\_n\# \\mid L\_n \\mid n!$ and $n! = \\Gamma\_n P\_n\#$. $\\square$

### **3.2 Mirrored Lighthouse Symmetry and Nested Factorial Segment Reconstruction**

Why is $F\_n = n!$ called the **Factorial Lighthouse**? Because for every integer $a \\in \{1, 2, \\dots, n\}$—whether $a$ is prime, a prime power $p^k \\le n$, or a composite modulus $\\le n$—we have $a \\mid n!$. Therefore, every multiple $M = k \\cdot n!$ acts as a **universal zero-phase beacon** where all modular waves of period $a \\le n$ simultaneously hit remainder zero!

#### Theorem 3.2 (Mirrored Lighthouse Phase Rebase & Quotient Shift — U10, U28)

Let $B \\ge 1$ be any anchor base (such as $B = n!$ or $B = P\_n\#$) and let $a \\ge 1$ be any modulus dividing $B$ ($a \\mid B$). Then for every anchor multiple $N = k \\cdot B$ ($k \\in \\mathbb\{N\}$) and every offset $t \\in \\mathbb\{N\}$:


1. **Forward Phase Rebase:** $(N + t) \\bmod a = t \\bmod a$.

2. **Mirrored Backward Symmetry (for $t \\le N$):** $$ a \\mid (N - t) \\iff a \\mid t \\iff a \\mid (N + t), \\qquad (N - t) \\bmod a = (a - (t \\bmod a)) \\bmod a. $$

3. **Exact Quotient Shift:** For any integer $x \\in \\mathbb\{N\}$, $$ \\left\\lfloor \\frac\{x + k B\}\{a\} \\right\\rfloor = \\left\\lfloor \\frac\{x\}\{a\} \\right\\rfloor + k \\cdot \\left(\\frac\{B\}\{a\}\\right). $$


Furthermore, in [TrackBC\_V69CPrimeCofactorAndLowerShield.lean](https://drive.google.com/file/d/1JSNeyVJh0smRq42KogkWd-vShsmbasV7/view) (lines 322–345), the kernel formalizes **Nested Factorial Segment Reconstruction** across consecutive Lighthouse levels $\\ell$ and $\\ell + 1$:

#### Theorem 3.3 (Nested Factorial Segment Reconstruction — v69\_factorial\_segment\_reconstruct)

For any midpoint $M \\in \\mathbb\{N\}$ and factorial level $\\ell \\in \\mathbb\{N\}$, let $F\_\\ell = \\operatorname\{factorialBase\}(\\ell)$ and $F\_\{\\ell+1\} = \\operatorname\{factorialBase\}(\\ell+1)$. Define:


- Outer factorial floor multiple: $M\_\{\\mathrm\{outer\}\} := \\operatorname\{factorialLowerMultiple\}(2M, \\ell+1) = F\_\{\\ell+1\} \\lfloor 2M / F\_\{\\ell+1\} \\rfloor$,

- Next-factorial residual phase: $\\Phi\_\{\\ell+1\}(M) := \\operatorname\{v69NextFactorialPhase\}(M, \\ell) = 2M \\bmod F\_\{\\ell+1\}$,

- Local factorial segment index: $\\operatorname\{Seg\}*\\ell(M) := \\operatorname\{v69FactorialSegment\}(M, \\ell) = \\lfloor \\Phi*\{\\ell+1\}(M) / F\_\\ell \\rfloor$,

- Local factorial phase: $\\phi\_\\ell(M) := \\operatorname\{v69FactorialLocalPhase\}(M, \\ell) = \\Phi\_\{\\ell+1\}(M) \\bmod F\_\\ell$.


Then $2M$ is reconstructed identically across the two factorial shells without error:


$$ \\boxed\{M\_\{\\mathrm\{outer\}\} + \\operatorname\{Seg\}*\\ell(M) \\cdot F*\\ell + \\phi\_\\ell(M) = 2M.\} $$


*Proof (matching TrackBC\_V69C lines 334–345):* By outer Euclidean division (factorial\_reconstruct), $M\_\{\\mathrm\{outer\}\} + \\Phi\_\{\\ell+1\}(M) = 2M$. By inner Euclidean division (AnchoredModular.reconstruct), $\\operatorname\{Seg\}*\\ell(M) \\cdot F*\\ell + \\phi\_\\ell(M) = \\Phi\_\{\\ell+1\}(M)$. Substituting the inner identity into the outer identity closes the proof by integer linear arithmetic (omega). $\\square$

## **4. Modular 'Waves', the Prefix Mask, and Wave Segments**

### **4.1 Single-Prime Modular Waves and Paired Forbidden Roots (U08)**

As the radius $R$ advances across the physical carrier $\\Phi\_M$, each odd prime $p \\ge 3$ projects two modular divisibility waves onto the endpoint pair $(L\_R, U\_R) = (M - R, M + R)$:


- **Lower Wave:** $p \\mid L\_R \\iff p \\mid (M - R) \\iff R \\equiv M \\pmod p$.

- **Upper Wave:** $p \\mid U\_R \\iff p \\mid (M + R) \\iff R \\equiv -M \\pmod p$.

#### Theorem 4.1 (Paired Forbidden Residue Dichotomy — LocalResidueCount.lean / U08)

For any midpoint $M \\ge 3$ and odd prime $p \\ge 3$, define the paired forbidden residue set $\\mathcal\{F\}\_p(M) := \{M \\bmod p,\\ (-M) \\bmod p\} \\subseteq \\mathbb\{Z\}/p\\mathbb\{Z\}$. Then the number of forbidden residue classes modulo $p$, denoted $\\nu\_p(2M) := \\vert\{\}\\mathcal\{F\}\_p(M)\\vert\{\}$, and the number of surviving residue classes $p - \\nu\_p(2M)$ obey the exact dichotomy:


$$ \\nu\_p(2M) = \\begin\{cases\} 1, & \\text\{if \} p \\mid M \\text\{ (Target-Resonant Prime: \} M \\equiv -M \\equiv 0 \\pmod p\\text\{)\}, \\ 2, & \\text\{if \} p \\nmid M \\text\{ (Non-Resonant Prime: \} M \\not\\equiv -M \\pmod p\\text\{)\}, \\end\{cases\} $$


and therefore the local wave survival count over one full period of length $p$ is:


$$ \\vert\{\}(\\mathbb\{Z\}/p\\mathbb\{Z\}) \\setminus \\mathcal\{F\}\_p(M)\\vert\{\} = p - \\nu\_p(2M) = \\begin\{cases\} p - 1, & \\text\{if \} p \\mid 2M, \\ p - 2, & \\text\{if \} p \\nmid 2M. \\end\{cases\} $$


*Proof:* In $\\mathbb\{Z\}/p\\mathbb\{Z\}$ with $p$ an odd prime ($\\gcd(2, p) = 1$), $M \\equiv -M \\pmod p \\iff 2M \\equiv 0 \\pmod p \\iff p \\mid M$. When $p \\mid M$, both waves collapse into the single resonant root $R \\equiv 0 \\pmod p$ ($\\nu\_p(2M) = 1$). When $p \\nmid M$, the two roots $M \\bmod p$ and $(-M) \\bmod p$ are distinct ($\\nu\_p(2M) = 2$). $\\square$

### **4.2 Multi-Prime CRT Wave Product and Prefix Masks (U09)**

Fix a prefix cutoff $z \\ge 2$ and let $P\_z = \\prod\_\{p \\le z\} p$ (or the odd primorial $O\_z = \\prod\_\{3 \\le p \\le z\} p$) be the prefix primorial. By the Chinese Remainder Theorem (ZMod.chineseRemainder in PrimeGeneratorCRT.lean), the set of prefix-clear residue classes modulo $P\_z$,


$$ \\mathcal\{A\}\_z(2M) := \\bigl\{ a \\in \{0, \\dots, P\_z - 1\} : a \\not\\equiv M \\pmod 2 ;\\land; \\forall p \\in \[3, z\]\\text\{ prime\},\\ p \\nmid (M - a) \\land p \\nmid (M + a) \\bigr\}, $$


has exact full-period cardinality (U09):


$$ \\vert\{\}\\mathcal\{A\}*z(2M)\\vert\{\} = \\prod*\{\\substack\{3 \\le p \\le z \\ p \\text\{ prime\}\}\} \\bigl(p - \\nu\_p(2M)\\bigr) = \\prod\_\{\\substack\{3 \\le p \\le z \\ p \\mid M\}\} (p - 1) \\prod\_\{\\substack\{3 \\le p \\le z \\ p \\nmid M\}\} (p - 2). $$

### **4.3 Proper Prefix Masks vs. Raw Divisibility (The Self-Prime Exemption U05, U11)**

A critical distinction in the 5UP kernel separates **raw divisibility** ($p \\mid x$) from a **proper composite strike** ($p \\mid x \\land p \< x$):


- If a prime $p \\le z$ satisfies $p \\mid L\_R$ and $L\_R = p$ (which occurs at the single radius $R = M - p$), then $L\_R = p$ is **prime**, not composite!

- Deleting $R = M - p$ via a naive congruence filter $R \\not\\equiv M \\pmod p$ would falsely delete a genuine Goldbach witness whenever $U\_\{M-p\} = 2M - p$ is also prime!


To preserve 100% of true witnesses, the native kernel defines the **Proper Upper Prefix (v67UpperPrefix M z R)** and **Proper Lower Source Mask (v67SourceMask z L)** (TrackBC\_V69A, TrackBC\_V69B):


$$ \\operatorname\{v67UpperPrefix\}(M, z, R) :\\iff \\forall q \\in \[2, z\]\\text\{ prime\},\\quad q \< U\_R \\implies q \\nmid U\_R, $$


$$ \\operatorname\{v67SourceMask\}(z, L) :\\iff \\forall p \\in \[2, z\]\\text\{ prime\},\\quad p = L ;\\lor; p \\nmid L. $$

### **4.4 Wave Segments and Exact Placed Residue Counts (v68ExactPlacementCount / A4.6)**

Because the physical radius carrier $\\Phi\_M \\subseteq \[0, M-3\]$ is a bounded interval of length $\< M$ whereas the primorial period $P\_z$ grows rapidly with $z$, a physical carrier is almost never a full primorial period—it is a **clipped wave segment**. The 5UP kernel prohibits approximating segment counts by $\\frac\{\\vert\{\}I\\vert\{\}\}\{P\_z\}\\vert\{\}\\mathcal\{A\}\_z\\vert\{\}$ and instead evaluates every wave segment using exact integer floor differences (v68ExactPlacementCount, A4.6, U11):

#### Theorem 4.2 (Exact Translated Wave-Segment Count & Signed Remainder Identity — v68\_exact\_placement\_count / A4.6)

1. **Single Residue Class in an Inclusive Interval (A4.6):** For any integers $A \\le B$, modulus $d \\ge 1$, and residue $r \\in \{0, \\dots, d-1\}$, the exact count of integers $x \\in \[A, B\]$ satisfying $x \\equiv r \\pmod d$ is: $$ C\_\{\[A,B\]\}(d, r) = \\left\\lfloor \\frac\{B - r\}\{d\} \\right\\rfloor - \\left\\lfloor \\frac\{A - 1 - r\}\{d\} \\right\\rfloor. $$

2. **Half-Open Span Placement (v68ExactPlacementCount):** Over a half-open segment $\[a\_0, a\_0 + n)$ of length $n \\ge 0$ and modulus $P \\ge 1$, the number of hits from a residue class set $\\mathcal\{A\} \\subseteq \\mathbb\{Z\}/P\\mathbb\{Z\}$ satisfies the exact integer balance (v68\_joint\_signed\_placement\_identity, v69\_bilateral\_signed\_placement\_identity): $$ P \\cdot \\operatorname\{v68ExactPlacementCount\}(a\_0, n, P, \\mathcal\{A\}) = n \\cdot \\vert\{\}\\mathcal\{A\}\\vert\{\} + \\operatorname\{v68PlacementNumerator\}(a\_0, n, P, \\mathcal\{A\}), $$ where $\\operatorname\{v68PlacementNumerator\}(a\_0, n, P, \\mathcal\{A\}) \\in \\mathbb\{Z\}$ is the exact finite sum of fractional-boundary phase remainders across $r \\in \\mathcal\{A\}$.

3. **Exact Raw Bi-Rough Survivor Formula (U11):** With $T = \\max(3, z+1)$, the raw bi-rough shell $\\operatorname\{Raw\}(M,z) = \\operatorname\{v69RawBiRoughShell\}(M,z)$ has exact cardinality: $$ \\vert\{\}\\operatorname\{Raw\}(M,z)\\vert\{\} = \\sum\_\{a \\in \\mathcal\{A\}\_z(2M)\} \\left( \\left\\lfloor \\frac\{M - a\}\{P\_z\} \\right\\rfloor - \\left\\lfloor \\frac\{T - 1 - a\}\{P\_z\} \\right\\rfloor \\right) + \\operatorname\{Exc\}\_z(2M, M), $$ where $\\operatorname\{Exc\}\_z(2M, M) = \#\{p \\le z \\text\{ odd prime\} : \\forall q \\le z\\text\{ prime\},\\ q \< 2M - p \\implies q \\nmid (2M - p)\}$ counts the self-prime prefix survivors.

## **5. 'Flicker' as It Pertains to Modular Waves and Stage Transitions**

### **5.1 What Is 'Flicker' in 5UP / 5iBER Space?**

In the 5UP architecture ([ProjectReview Synthesis Part I](https://drive.google.com/file/d/1uv9PGj1o3HA7FwWgJkyDXvic9LBtCQaW/view) PR-002-016, TrackA\_FlickerPhysicalBridge\_v0\_6\_0.lean, TrackBC\_V62CFlickerOwnerTurnover.lean), **Flicker** refers to the discrete, non-monotone oscillation of survivor sets and witness counts across two orthogonal transitions:


1. **Horizontal Target-Shift Flicker ($E \\mapsto E + 2$ or $M \\mapsto M + d$):** As the target midpoint advances from $M$ to $M + 1$, the lower and upper modular waves $R \\equiv \\pm M \\pmod p$ counter-rotate in phase ($\\Delta(M \\bmod p) = +1$, $\\Delta((-M) \\bmod p) = -1$), causing composite strikes to jump between coordinates and creating a turnover of gained and lost survivors.

2. **Vertical Prime-Stage Flicker ($p\_k \\mapsto p\_\{k+1\}$):** As a new prime $p$ is added to the sieve prefix on a fixed finite window, the newly blocked first-owner hits $N\_p = \\vert\{\}F\_p(M)\\vert\{\}$ deviate from the ideal CRT period fraction $\\frac\{\\nu\_p(2M)\}\{p\} S\_\{p^-\}$ by an integer phase fluctuation $\\delta\_p$.

### **5.2 Set-Symmetric-Difference Flicker and Owner Turnover (V62C)**

Let $S\_1, S\_2 \\subseteq \\Phi$ be two finite survivor or witness sets (for instance, at consecutive midpoints $M$ and $M+1$, or under two phase shifts). Define the **Gain Set**, **Loss Set**, **Retained Core**, and **Flicker Set**:


$$ \\operatorname\{Gain\}(S\_1, S\_2) := S\_2 \\setminus S\_1, \\qquad \\operatorname\{Loss\}(S\_1, S\_2) := S\_1 \\setminus S\_2, \\qquad \\operatorname\{Core\}(S\_1, S\_2) := S\_1 \\cap S\_2, $$


$$ \\operatorname\{Flicker\}(S\_1, S\_2) := S\_1 \\triangle S\_2 = (S\_1 \\setminus S\_2) \\sqcup (S\_2 \\setminus S\_1). $$

#### Theorem 5.1 (Exact Turnover & Transported Witness Reserve — v69\_transported\_witness\_reserve / U33)

For any two finite sets $S\_1, S\_2$ with cardinalities $w\_\{\\mathrm\{old\}\} = \\vert\{\}S\_1\\vert\{\}$, $w\_\{\\mathrm\{next\}\} = \\vert\{\}S\_2\\vert\{\}$, $\\operatorname\{gain\} = \\vert\{\}S\_2 \\setminus S\_1\\vert\{\}$, and $\\operatorname\{loss\} = \\vert\{\}S\_1 \\setminus S\_2\\vert\{\}$:


1. **Exact Turnover Balance (ET2 / ET10):** $$ w\_\{\\mathrm\{next\}\} + \\operatorname\{loss\} = w\_\{\\mathrm\{old\}\} + \\operatorname\{gain\}, \\qquad \\vert\{\}\\operatorname\{Flicker\}(S\_1, S\_2)\\vert\{\} = \\operatorname\{gain\} + \\operatorname\{loss\}. $$

2. **Transported Witness Reserve (v69\_transported\_witness\_reserve in TrackBC\_V69D):** If $f\_\{\\mathrm\{old\}\} \\le w\_\{\\mathrm\{old\}\}$, $f\_\{\\mathrm\{next\}\} \\le w\_\{\\mathrm\{next\}\}$, and $\\operatorname\{loss\} \\le \\operatorname\{lossCap\}$, then: $$ \\max\\bigl(f\_\{\\mathrm\{next\}\},\\ f\_\{\\mathrm\{old\}\} - \\operatorname\{lossCap\}\\bigr) \\le w\_\{\\mathrm\{next\}\}. $$

### **5.3 The Signed Prime-Stage Flicker Telescope (U07, U13)**

On a fixed midpoint $M \\ge 3$, partition the composite-blocked physical radii $\\mathcal\{B\}\_M = \\Phi\_M \\setminus \\mathcal\{G\}\_M$ by the **least proper prime factor** of the blocked pair (U07):


$$ p^*(R) := \\min\\bigl\{ p \\text\{ prime\} : (p \\mid L\_R \\land p \< L\_R) ;\\lor; (p \\mid U\_R \\land p \< U\_R) \\bigr\}, \\qquad F\_p(M) := \{R \\in \\mathcal\{B\}\_M : p^*(R) = p\}. $$


Because $p^\*(R)$ is unique, the first-owner fibers $F\_p(M)$ are pairwise disjoint and satisfy the exact conservation law:


$$ \\Phi\_M = \\mathcal\{G\}*M \\sqcup \\bigsqcup*\{p \\le \\sqrt\{2M - 3\}\} F\_p(M), \\qquad \\vert\{\}\\mathcal\{G\}*M\\vert\{\} = \\vert\{\}\\Phi\_M\\vert\{\} - \\sum*\{p \\le \\sqrt\{2M - 3\}\} \\vert\{\}F\_p(M)\\vert\{\}. $$

#### Theorem 5.2 (Exact Signed Prime-Stage Flicker Telescope — U13 / PR-047-001)

Let $p\_1 \< p\_2 \< \\dots \< p\_r$ be the odd primes up to $z = \\lfloor\\sqrt\{2M - 3\}\\rfloor$. Let $S\_\{p\_j^-\}$ be the number of physical radii surviving all proper prime strikes $\< p\_j$, and let $S\_\{p\_j\} = S\_\{p\_j^-\} - \\vert\{\}F\_\{p\_j\}(M)\\vert\{\}$ be the number surviving through $p\_j$. Define the **Integer Stage Flicker Residual**:


$$ \\delta\_\{p\_j\}(M) := p\_j \\cdot \\vert\{\}F\_\{p\_j\}(M)\\vert\{\} - \\nu\_\{p\_j\}(2M) \\cdot S\_\{p\_j^-\} \\in \\mathbb\{Z\}. $$


Then at every prime stage $p\_j$,


$$ p\_j S\_\{p\_j\} = \\bigl(p\_j - \\nu\_\{p\_j\}(2M)\\bigr) S\_\{p\_j^-\} - \\delta\_\{p\_j\}(M), $$


and telescoping across $j = 1, \\dots, r$ decomposes the exact Goldbach witness count $\\vert\{\}\\mathcal\{G\}*M\\vert\{\} = S*\{p\_r\}$ into the rational product main term minus the weighted sum of stage flicker residuals:


$$ \\vert\{\}\\mathcal\{G\}*M\\vert\{\} = \\vert\{\}\\Phi\_M\\vert\{\} \\prod*\{j=1\}^\{r\} \\left(1 - \\frac\{\\nu\_\{p\_j\}(2M)\}\{p\_j\}\\right) - \\sum\_\{j=1\}^\{r\} \\frac\{\\delta\_\{p\_j\}(M)\}\{p\_j\} \\prod\_\{i=j+1\}^\{r\} \\left(1 - \\frac\{\\nu\_\{p\_i\}(2M)\}\{p\_i\}\\right). $$

## **6. Modular 'Shears' as They Project Across the Number Line**

### **6.1 Stride-Two Affine Shear Rays (TrackBC\_V70D–V70F)**

Why do modular strikes appear to "flicker" when viewed at a single midpoint $M$, yet align into rigid, periodic stripes when viewed across the 2D $(M, R)$ plane? The answer is **Modular Shear Geometry**, formalized in TrackBC\_V70DWaveShearRay.lean, TrackBC\_V70EWaveStrikeTransitions.lean, TrackBC\_V70FWaveOwnerSquareActivation.lean, and [TrackBC\_V70ACPrimeEXWaveLayers.lean](https://drive.google.com/file/d/1SXyhXOqeisAhT0ofgFU6ddK9B8zyq6zj/view).


Fix an integer lower endpoint $L\_0 = M\_0 - R\_0$ and advance both the midpoint and radius simultaneously along the diagonal ray:


$$ (M\_j, R\_j) := (M\_0 + j,\\ R\_0 + j), \\qquad j = 0, 1, 2, \\dots $$


Along this **Affine Shear Ray** (v70ShearRay):


1. **Lower Endpoint Invariance (v70\_shear\_lower\_fixed):** $$ L\_\{R\_j\}(M\_j) = (M\_0 + j) - (R\_0 + j) = M\_0 - R\_0 = L\_0. $$ Because $L\_0$ is completely invariant along the shear ray, **every lower proper strike, lower prime-ness (Prime L\_0), and lower species histogram is 100% constant for all $j \\ge 0$ (v70\_shear\_lower\_proper\_strike\_stable)!**

2. **Upper Endpoint Stride-Two Progression:** $$ U\_\{R\_j\}(M\_j) = (M\_0 + j) + (R\_0 + j) = (M\_0 + R\_0) + 2j = U\_0 + 2j. $$ As $j$ increments by $1$, the upper endpoint $U\_j$ advances across the odd integers in an exact arithmetic progression of **stride 2**!


Symmetrically, fixing the upper endpoint $U\_0 = M\_0 + R\_0$ and stepping $(M\_j, R\_j) = (M\_0 + j, R\_0 - j)$ keeps $U\_0$ invariant while advancing the lower endpoint $L\_j = L\_0 + 2j$ with stride $2$.

### **6.2 Exact Prime-Power Shear Periodicity (TrackBC\_V70AC / ECS-STRIPE-11)**

Along any affine shear ray $U\_j = U\_0 + 2j$, every odd prime power $p^a$ ($p \\ge 3$ prime, $a \\ge 1$) projects an exact periodic divisibility stripe:

#### Theorem 6.1 (Raw Prime-Power Shear Periodicity & Exact PrimeEX Depth Periodicity — [TrackBC\_V70ACPrimeEXWaveLayers.lean](https://drive.google.com/file/d/1SXyhXOqeisAhT0ofgFU6ddK9B8zyq6zj/view))

Let $M, R, j, p, a \\in \\mathbb\{N\}$ with $U\_j = \\operatorname\{v58Upper\}(M, R) + 2j$. Then:


1. **Nested Power Inclusion (v70\_prime\_power\_layer\_nested):** For every $M, p, a \\in \\mathbb\{N\}$, $$ \\operatorname\{v70UpperPrimePowerLayer\}(M, p, a + 1) \\subseteq \\operatorname\{v70UpperPrimePowerLayer\}(M, p, a). $$

2. **Raw $p^a$-Divisibility Shear Period is $p^a$ (v70\_prime\_power\_shear\_period):** $$ p^a \\mid \\bigl(U\_0 + 2j\\bigr) \\quad\\Longleftrightarrow\\quad p^a \\mid \\bigl(U\_0 + 2(j + p^a)\\bigr). $$ Because $\\gcd(2, p^a) = 1$ for every odd prime $p \\ge 3$, $2$ is invertible modulo $p^a$, so the congruence $U\_0 + 2j \\equiv 0 \\pmod\{p^a\} \\iff j \\equiv -2^\{-1\} U\_0 \\pmod\{p^a\}$ hits **exactly one shear index $j$ in every contiguous window of $p^a$ steps**.

3. **Exact PrimeEX Valuation $v\_p(U\_j) = a$ Shear Period is $p^\{a+1\}$ (v70\_prime\_power\_exact\_depth\_shear\_period):** $$ \\Bigl(p^a \\mid (U\_0 + 2j) ;\\land; p^\{a+1\} \\nmid (U\_0 + 2j)\\Bigr) \\quad\\Longleftrightarrow\\quad \\Bigl(p^a \\mid (U\_0 + 2(j + p^\{a+1\})) ;\\land; p^\{a+1\} \\nmid (U\_0 + 2(j + p^\{a+1\}))\\Bigr). $$ Over one full period of $p^\{a+1\}$ shear steps, $p^a$ strikes $U\_j$ exactly $p$ times, of which $1$ strike is absorbed by the deeper layer $p^\{a+1\} \\mid U\_j$ and **exactly $p - 1$ strikes have exact PrimeEX depth $v\_p(U\_j) = a$**.


*Proof (matching TrackBC\_V70AC lines 59–92):*


- For (2), $U\_0 + 2(j + p^a) = p^a \\cdot 2 + (U\_0 + 2j)$. Since $p^a \\mid p^a \\cdot 2$ (⟨2, rfl⟩), Nat.dvd\_add\_iff\_left yields $p^a \\mid (U\_0 + 2j) \\iff p^a \\mid (U\_0 + 2(j + p^a))$.

- For (3), since $p^a \\mid p^\{a+1\}$ (Nat.pow\_dvd\_pow p (Nat.le\_succ a)), we have $p^a \\mid p^\{a+1\} \\cdot 2$, so a shift by $p^\{a+1\}$ preserves $p^a$-divisibility (ha), and applying (2) at exponent $a + 1$ shows that a shift by $p^\{a+1\}$ also preserves $\\neg(p^\{a+1\} \\mid \\cdot)$ (not\_congr ha1). Combining via and\_congr completes the proof. $\\square$

### **6.3 Cross-Wave Shear GCD and Fixed-Cutoff Primorial Phase Transport (v69\_short\_wave\_gcd & A4.10)**

When two distinct shear steps $j$ and $j + h$ are compared along a primorial or owner progression $j A + u$ with $\\gcd(u, A) = 1$, their shared prime factors are strictly controlled by the step distance $h$:

#### Theorem 6.2 (Short-Wave Shear GCD Law — v69\_short\_wave\_gcd in [TrackBC\_V69A](https://drive.google.com/file/d/1mz5X2-4ZuH1J8M8dMDOOJ4M7kRHYwOHJ/view))

For any integers $A, u, j, h \\in \\mathbb\{N\}$ with $\\gcd(u, A) = 1$:


$$ \\gcd\\bigl(j A + u,\\ (j + h) A + u\\bigr) = \\gcd(j A + u,\\ h). $$


In particular, if $1 \\le h \< p$ for a prime $p \\nmid A$, then $p$ **cannot** simultaneously divide both $j A + u$ and $(j + h) A + u$!

#### Theorem 6.3 (Fixed-Modulus & Primorial Phase Shift Transport — A4.10 / U12)

For any integers $A \\le B$, modulus $d \\ge 1$, residue $r$, and shift $k \\in \\mathbb\{N\}$, advancing the upper interval boundary by $k \\cdot d$ increments the exact placed residue count by $k$ while preserving the boundary remainder phase identically:


$$ \\left\\lfloor \\frac\{B + k d - r\}\{d\} \\right\\rfloor - \\left\\lfloor \\frac\{A - 1 - r\}\{d\} \\right\\rfloor = \\left(\\left\\lfloor \\frac\{B - r\}\{d\} \\right\\rfloor - \\left\\lfloor \\frac\{A - 1 - r\}\{d\} \\right\\rfloor\\right) + k. $$


Consequently, at any fixed cutoff $z$, advancing the midpoint by the primorial period $M \\mapsto M + P\_z$ preserves the allowed residue set $\\mathcal\{A\}\_z(2(M + P\_z)) = \\mathcal\{A\}\_z(2M)$ and increments the raw bi-rough survivor count by exactly one full period of allowed classes (U12):


$$ \\vert\{\}\\operatorname\{Raw\}(M + P\_z, z)\\vert\{\} = \\vert\{\}\\operatorname\{Raw\}(M, z)\\vert\{\} + \\vert\{\}\\mathcal\{A\}\_z(2M)\\vert\{\}. $$

## **7. Summary of Volume I Declarations & Crosswalk to Volume II**

| **Section** | **Core Mathematical Object** | **Verified Native Lean 4 Binding** |
| - | - | - |
| **Section 1** | Unit Procession $(n, \\operatorname\{LPF\}(n), n/\\operatorname\{LPF\}(n))$, Physical Carrier $\\Phi\_M$, Parabola $C\_M(R) = M^2 - R^2$ | UnitProgression.isUnit\_inv\_iff\_prime, v56PhysicalOffsets, v69\_parabola\_product\_eq\_sq\_sub, v69\_parabola\_secant\_chord |
| **Section 2** | Euclidean Signature $(d, Q\_d, r\_d)$, Affine Scale Depth, PrimeEX $(\\omega, \\Omega, \\Delta\_\{\\mathrm\{EX\}\}, h)$ | omega5UP, bigOmega5UP, exponentExcess5UP, v71NativeShapeCount, v71\_c3c\_native\_shape\_increment |
| **Section 3** | Primorial $P\_n\#$, LCM $L\_n$, Factorial Lighthouse $n! = \\Gamma\_n P\_n\#$, Nested Factorial Reconstruction | v69\_factorial\_segment\_reconstruct, v69\_cube\_lighthouse\_primality |
| **Section 4** | Paired Forbidden Roots $\\nu\_p(2M) \\in \{1, 2\}$, Proper Prefix Masks, Placed Wave Segments | v67UpperPrefix, v67SourceMask, v68ExactPlacementCount, v69\_bilateral\_signed\_placement\_identity |
| **Section 5** | Set-Symmetric-Difference Flicker, Signed Stage Telescope $\\delta\_p$, Transported Reserve | v69\_transported\_witness\_reserve, v69\_bonferroni3\_h4\_signed\_identity |
| **Section 6** | Stride-2 Affine Shear Rays $U\_j = U\_0 + 2j$, Shear Periods $p^a$ and $p^\{a+1\}$, Short-Wave GCD | v70\_prime\_power\_shear\_period, v70\_prime\_power\_exact\_depth\_shear\_period, v69\_short\_wave\_gcd |


**Next Volume (Doc-Op 2 — Volume II):** Sections 7–10 covering the 8 Historical Bottlenecks of Affirmative Proof Attempts, the Complete Set-Theory Lattice (Raw, $Q^*$, $K$, $H$, $B^*$, $SP$, $J$), Exact Species Combinatorics & Euler Generating Functions, and the New Exact Strike Conservation & 3-Stage Generating Function Identity.

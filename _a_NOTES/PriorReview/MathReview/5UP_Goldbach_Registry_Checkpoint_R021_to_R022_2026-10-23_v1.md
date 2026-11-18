# 5UP–MUR–Space — R021 → R022 Checkpoint

**Canonical parent R020C SHA256:** `ec8c2d0b9c4e9ff4eb11e7db98ce6a72f911d605c010699fadc7dcb73e1629ef`. **R021:** 611 total theorem records (590 inherited unchanged +21 new), 129 sources (124 inherited unchanged +5 new), 1326 dependency links. Historical versions are append-only and must remain unchanged.

## Universal finite-carrier arithmetic established

R021 uses the canonical R020C prime-source A and upper rough-semiprime B pools, with active odd primes r≤z=⌊E^(1/3)⌋ not dividing E. Define hit multiplicity m_E(n)=#{r:r|(E−n)}. With b_k(m)=Σ_{j≤k}(−1)^j binom(m,j), odd b_{2h+1}(m) is an indicator lower bound, even b_{2h}(m) an upper bound. The exact signed sufficient certificate is

`C_h(E)=Σ_{A} b_{2h+1}(m_E(a)) − Σ_{B} b_{2h}(m_E(b)) + (s−u)`.

The universal conditional theorem is `C_h≤S−U=PP−SS≤PP`, hence `C_h>0` implies a prime Goldbach witness.

For h=2 the error is *exactly* the sum of lower-source sixfold binomial collision penalties and upper-cofactor fivefold binomial collision penalties. The same certificate is an exact linear combination of CRT prime-in-progression moments up to order 5 and rough-semiprime-in-progression moments up to order 4, with genuine physical range cutoffs. Distinct-prime product bounds cap the number of active screen hits; for all E≤1,200,000 the seventh/sixth-order screen is **algebraically exact**, although a complete all-target positivity proof beyond the tested sample still requires its separate numerical/analytic step.

## Spectral result and explicit limitation

R020C's character identity retains an exact projection to small active primes and orthogonal remainder. The coefficient L² mass on characters nonprincipal at some omitted high prime is `α(1−α_high)`. If W=odd primorial to z exceeds E, character orthogonality gives

`Σ_{χ≠χ0}|Aχ−Bχ|² = φ(W)(P+T)−(P−T)²`.

The resulting *unweighted global Cauchy* bound for |epsilon| can be enormously larger than the main. At E=1,000,000 its ratio to α(P−T) is about 1.439×10^16, so this provider fails on that explicit finite case. The Fourier representation remains exact; R022 needs conductor-specific signed cancellation or independently certified high-conductor remainders.

## Numeric and independent checks

- Primary: **610** targets (every even E=6..1200 plus 10 selected larger targets to 1,200,000). Exact-self fifth/fourth certificates positive **610/610**; third/second **608/610**; conservative-self fifth/fourth **609/610**.
- Independent Eratosthenes and separate ordered prime-product semiprime generator: **307** targets through 1.2 million, exact margins/losses and product caps matched.
- Independently enumerated CRT AP moments: **8** targets, **15,167** modulus cases, **72** moment equalities.
- At E=1,000,000, fifth/fourth certified margin **3728**, exact signed source capacity gap **3794**, sixfold source loss 0, fivefold cofactor loss **66**. These arithmetic populations retain source-self exceptions and the physical lower endpoint.

## R022 main operation

1. Develop an independent asymptotic or explicit finite-target **one-sided lower bound for C_2(E)**, using the exact finite CRT moment formula. This requires prime and rough-semiprime phase-progressions, physical interval clipping, prime squares and source-self exceptions. A generic high-modulus PNT-in-AP assertion is not an available theorem.
2. Use signed cofactor/prime correlations, small-conductor projections, and quantitative upper bounds on fivefold cofactor collision populations; compare the resulting gain against R020C's main coefficient `6 C₂ exp(-γ)(1−log2)≈0.6824`.
3. Compile sitewise signed-binomial and physical source/semiprime finite-set lemmas in the source-routed Lean host, then prove typed BC15/BC16 transport. Archive compiler output and `#print axioms`; the R021 draft is staged/uncompiled in this session.
4. Prove a strictly positive lower certificate for all sufficiently large even E (or exhibit a concrete mathematical obstruction to the proposed bound), verify the finite base including 4=2+2, and preserve all prior sources.

**Current global closure:** open analytic proof obligation, with exact universal identities and independent finite successful certificates.

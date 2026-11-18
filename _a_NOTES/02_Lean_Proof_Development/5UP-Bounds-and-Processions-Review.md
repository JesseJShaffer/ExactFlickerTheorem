# 5UP: current bounds, new Lean module, and proposed processions

The existing definitions support two further unconditional estimates now: an odd-multiplier refinement of the square bound, and a lower bound for the reserve after sieving by prime 2. No additional dataset or large user-run script is needed for these proofs. Completing the universal Goldbach conclusion still requires a stronger theoretical estimate controlling paired survivors and subsequent losses in the actual finite interval.

## Current checkpoint and new module

The user supplied successful builds through `LPFSlidingCoverageSquareBound`, with only `[propext, choice, Quot.sound]` in the printed dependencies. The new file is `LPFSlidingCoverageOddBound.lean`. Its source has been reviewed against that checkpoint; its Lean compilation remains pending.

Independent finite checks for M=2..200 passed for 3,269 weighted stage cases and 593 reserve cases, using explicit window-start enumeration. Source checks found no missing referenced project declarations or declaration-name collisions. These checks supplement the argument; they do not replace Lean compilation.

The target is E = 2M, with offsets 0 <= R <= M-2 and endpoints M-R and M+R. A genuine obstruction requires a prime divisor strictly smaller than its endpoint. Window widths satisfy 1 <= L <= M-1, and each offset has coverage weight at most c = min(L, M-L).

For a first obstruction at p > 2, choose an obstructed endpoint x = p*t. The square module gives p <= t <= floor((2M-2)/p). If t were even, 2 would already genuinely obstruct x, contradicting first ownership by p. Thus t is odd.

Writing D_p = floor((2M-2)/p), the new count is

\[
A_p(M)=\max\left(0,\left\lfloor\frac{D_p+1}{2}\right\rfloor-
\left\lfloor\frac p2\right\rfloor\right).
\]

The new module proves

\[
\operatorname{firstLoss}(M,L,p)\le c\,A_p(M)\quad(p>2).
\]

The existing square bound is retained at p=2. The new envelope is proved no larger than the old envelope at every stage. Reflection may identify two endpoints, so the proof uses a cardinality upper bound and does not assume reflection is injective over both endpoint branches.

Independently, the odd lower endpoints 3,5,...,M give floor((M-1)/2) distinct reflected offsets surviving the prime-two stage. Every admissible width covers each such offset at least once. Therefore

\[
\left\lfloor\frac{M-1}{2}\right\rfloor
\le \operatorname{reserve}(M,L,2).
\]

The final length-one theorem uses these proved bounds, leaving only an explicit strict integer-sum comparison as its hypothesis. That comparison is a sufficient condition; it is not claimed to hold universally.

## What the small diagnostic establishes

These are finite arithmetic calculations, not kernel-checked instances or universal estimates. Here L=1 and z=2; the reserve and actual loss use genuine proper obstructions.

| E | Exact reserve | Old square tail upper bound | Odd-multiplier tail upper bound |
|---:|---:|---:|---:|
| 20 | 4 | 4 | 2 |
| 200 | 49 | 132 | 67 |
| 2,000 | 499 | 2,006 | 1,006 |
| 20,000 | 4,999 | 25,484 | 12,750 |

At E=200, the actual remaining loss is 41 and successful coverage is 8. Thus the refined bound is valid but still too large to certify the strict comparison at this cutoff. The explicit cutoff-two criterion already fails at E=60: its upper bound and reserve lower bound both equal 14.

This identifies the missing information: further exclusions by small primes, duplicated reflected hits, and the dependence between the two endpoints. A larger scan cannot turn a false universal estimate into a theorem.

## Assessment of the five proposed 5UP processions

These coordinates can organize experiments and conjectures. Their definitions do not themselves establish a new bound. Any claimed geometric implication needs a precise inequality linking the coordinates to the existing loss and reserve quantities.

| Procession | Valid mathematical content | Correction and role in the proof |
|---|---|---|
| Totient | For N>=1, phi(N) counts coprime residues and N/phi(N) measures their reciprocal density. | The ratio is determined by the distinct prime divisors of N. High values do not occur only at primorials: 6,12,18 all have ratio 3. It does not locate a long prime-free interval. For Goldbach, use paired allowed residues for E and a sieve modulus Q. |
| Proximity | Distances to adjacent primes describe the observed local gaps. | With strictly previous and strictly next primes, both distances are positive at a prime. For N=5 they are 2 and 2. With inclusive neighbors, both vanish at a prime; for composite N their sum is the containing gap. The previous prime is undefined at N<=2 under the strict convention. Ordinary gaps alone do not guarantee reflected prime pairs. |
| Omega | For N>=1, Omega counts prime factors with multiplicity and omega counts distinct factors. Equality characterizes square-free N; Omega=1 characterizes primes. | These are useful factorization features, but total factor counts do not determine where paired survivors occur. A prime power can have omega=1 without being prime. The new odd-cofactor lemma concerns t modulo 2; it is a different property from Omega(t) modulo 2. |
| Goldbach partition | Pair count and distance to the nearest pair directly measure the desired behavior. | Fix the anchor and window convention before defining K_min. Return an undefined/None value if the witness set is empty. A measured maximum over a finite sample is not a bound for all targets. |
| Dyadic scale | For N>=1, Y=floor(log_2 N), Z=N-2^Y gives N=2^Y+Z with 0<=Z<2^Y. | This is an exact scale decomposition. Z is not normalized; use Z/2^Y if a dimensionless coordinate is desired. A proof must control every relevant residual at every scale. A sufficient average prime density in a scale does not by itself control every reflected pair target. |

The totient product formula, already formalized in Mathlib, is

\[
\frac{N}{\phi(N)}=\prod_{p\mid N}\frac{p}{p-1}\qquad(N\ge1).
\]

It explains why changing prime exponents can leave the ratio unchanged. See [Mathlib's totient definitions and Euler product formula](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Totient.html).

A suitable explicit distance definition is

\[
K_{\min}(E,a)=\min\{|x-a|:2\le x\le E-2,\ x\text{ and }E-x\text{ are prime}\},
\]

when the set is nonempty. The anchor a must be fixed independently of the witness for this to measure a search distance. A radius and the number of positions in a window are distinct parameters. Count unordered Goldbach pairs separately by restricting x<=E/2.

## A precise CRT framework for the proposed coprimality and gap coordinates

Let P be a finite set of distinct primes, Q their product, and E an even target. Define the paired allowed residues

\[
\mathcal A_{E,Q}=\{a\in\mathbb Z/Q\mathbb Z:
\gcd(a,Q)=\gcd(E-a,Q)=1\}.
\]

The gcd conditions are independent of the chosen integer representatives. At each prime, the forbidden endpoint residues are 0 and E modulo p. They coincide exactly when p divides E. Thus the exact full-period density is

\[
\frac{|\mathcal A_{E,Q}|}{Q}
=\prod_{p\in P}\left(1-\frac{\nu_p(E)}p\right),
\qquad
\nu_p(E)=\begin{cases}1&p\mid E,\\2&p\nmid E.\end{cases}
\]

This is the paired quantity to use in place of phi(N)/N. It is the same one-or-two-residue collision structure already present in the project's paired-residue modules.

For a desert bound, the additional object is the **largest cyclic gap between successive allowed residues**, denoted G(E,Q). If it is at most g, every interval of g consecutive integer positions meets the periodic allowed set. Positive full-period density alone gives no useful small bound for this largest gap: the ordering and clustering of allowed residues matter.

This yields two concrete theoretical routes:

1. Prove a bound on G(E,Q), uniform in the required targets and phases, that fits inside the admissible paired interval. The trivial bound G<=Q is usually too large when Q is a primorial.
2. Prove lower bounds for allowed-residue counts in the actual short intervals, with phase and endpoint corrections, then combine them with upper bounds for later first-hit losses.

Raw coprimality excludes an endpoint equal to a sieving prime, while the project's genuine obstruction does not. Therefore raw CRT survivors give a subset suitable for a lower bound, but equality with genuine survivors needs endpoint corrections. Any final primality inference also needs the sieve cutoff to cover the required least prime factors and both endpoints to exceed one.

The substantive missing result is a uniform estimate strong enough to ensure

\[
\text{proved upper bound for later first-hit losses}
<\text{proved lower bound for the reserve}
\]

on the actual target intervals. The coordinate proposals suggest ways to search for it; the existing data and identities do not yet supply it.

## Immediate use

Place `LPFSlidingCoverageOddBound.lean` beside the compiled modules and check it with:

```bash
lake env lean LPFSlidingCoverageOddBound.lean
```

The file contains no `sorry`, `admit`, `decide`, `native_decide`, or new axiom declarations. Its printed dependency reports are for the new estimates and final conditional extraction theorem.

No large research script is requested at this stage. The useful next theoretical refinement is to retain exclusions by several small primes in the multiplier and reflected-endpoint counts, with an explicit error bound for incomplete CRT periods.

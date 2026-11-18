# R023 — Cubic cofactor completion, exact CRT collision capacity and sparse conductors

**Mathematics:** exact all-E elementary arithmetic statements under the stated physical guards, plus independent finite audits. **Lean:** source staged and uncompiled. **Global Goldbach strict-margin theorem:** open.

## 1. Parent and physical coordinates

The immutable canonical parent is R022 SHA-256 `243add5fc3ddacf2e10d004fc4fef5262e61fd5eef517b10d1672b4645dc4827`, 634 theorem objects and 134 source objects. R023 appends 24 new theorems and five sources without editing any predecessors. **Custody correction:** R022 actual records contain 23 additions (611→634), while its delta and validation `added` fields say 22; R023 records the discrepancy without modifying R022.

For even E=2M≥6, z=⌊E^(1/3)⌋, an upper rough semiprime is **b=pq** with p≤q odd primes, z<p, M≤pq≤E−3, and complementary physical odd lower position x=E−pq. The R021 active small primes are odd r≤z with r∤E. The variable q is a cofactor, *not* itself a Goldbach witness.

## 2. Cubic cofactor primality is exactly a finite modular wheel

Because `E < (z+1)^3` and `p ≥ z+1`, the entire physical interval obeys:

`z+1 ≤ q ≤ (E−3)/p < (z+1)^2`.

If q is composite, q has a prime divisor r≤√q<z+1, hence r≤z. Conversely, any prime q>z has no prime divisor ≤z. Therefore, universally on this carrier,

`q prime ⇔ (∀ prime r≤z, r ∤ q)`.

This transforms prime-cofactor recognition into a finite **complete small-prime wheel**, with no unsupported PNT-in-AP assumption and no test that x=E−pq is prime. The remaining external distribution issue concerns the lower-prime source and the eventual strict exchange margin.

## 3. Fivefold CRT labeled slots vs genuine cofactor capacity

For each five-element active subset D, d=∏D≤M, the raw odd cofactor q obeys

`q ≡ E*(p^-1 mod d) (mod d)`, equivalently a single odd residue mod `2d`, and

`max(p,ceil(M/p)) ≤ q ≤ floor((E−3)/p)`.

A single raw pair (p,q) may satisfy several different D. If m=m(E−pq) is the number of active primes dividing its complementary lower endpoint, it occurs in `C(m,5)` labeled fivefold intersections, while its actual R021 fivefold cofactor loss weight is `C(m−1,4)` (m≥5). Pascal's identity gives

`C(m,5)−C(m−1,4)=C(m−1,5)`.

Let C5(E) denote the distinct physical pairs in the union of all fivefold CRT congruences (including composite q). For a wheel W⊆primes≤z, define

`H23(E,W)=Σ_{(p,q)∈C5(E), q has no divisor in W} C(m(E−pq)−1,4)`.

Then the **universal sandwich** is

`0 ≤ LB(E) ≤ H23(E,W) ≤ H5wheel(E,W) ≤ H5raw(E)`.

For the complete cubic wheel W=primes≤z, the cofactor primality theorem makes the lower inequality **an equality**: `H23(E,full wheel)=LB(E)`.

## 4. Exact signed-margin mapping and constraints

R021's exact signed source/cofactor identity, retained by R022, is

`S_z(E)−U_z(E) = C2(E) + LA(E) + LB(E)`.

R023 defines the full-wheel arithmetic certificate `C23(E)=C2(E)+H23(E,full wheel)`, so

`C23(E)=S_z(E)−U_z(E)−LA(E)` and `C23(E)≤S_z−U_z≤C23(E)+H6raw(E)`.

The strict inequality `C23(E)>0` is sufficient for a Goldbach pair by the R019C/R021 source-countercase equivalence. Its all-large-even validity needs a distinct analytic argument; exact evaluation of the entire cofactor population is an arithmetic identity rather than such an argument.

For an explicit smaller-p cutoff K, the full-wheel `p≤K` summand equals R022's `LB_K` restricted credit and leaves the older `C22(E,K)` untouched.

## 5. Sparse conductor and sixfold source stopping rules

The odd CRT q progression step is `2d`. Its admissible q interval has span `<(z+1)^2`. Hence `2d ≥ (z+1)^2` forces each residue class to have at most one candidate q. The product of five distinct active odd primes is ≥15015, so **all even E≤5,177,716** satisfy the singleton rule for every fivefold modulus (or have no fivefold active subset).

For the R021 lower-prime source a>z, a sixfold hit requires `d6 | (E−a)` where d6 is the product of six distinct active primes. If the product of the six smallest active primes exceeds `E−z−1` (or fewer than six active primes exist), then `LA(E)=0`. The universal finite range **E≤255255** follows from `3·5·7·11·13·17=255255` and `E−a<E`.

These are exact arithmetic stopping rules; no hypothesis of independent residue phases is used.

## 6. Primary and independent audit evidence

- Primary: 119 targets up to E=10,000,002, including six larger stress targets. All parent-matched cofactor losses and CRT envelopes passed. On the 113 targets with inherited R021 baselines, C23 was positive for all.
- Independent: 20 targets through E=6,006,002, direct odd-q enumeration and a separate prime sieve with no CRT inverse; all compared fields matched.
- At E=1,000,000: R021 C2=3728; R022 3/5/7 envelope 101; extended-wheel 87; full-wheel exact LB=66, giving C23=3794 and independently verified LA=0. R022 partial K=150 gives 3741.
- At E=6,006,002: raw labeled fivefold count 5259; distinct weighted envelope 5110; 3/5/7 wheel 4039; extended wheel 3262; full wheel exact loss 2276. **No inherited source C2 is available for that stress target**, so this is a cofactor-capacity result, not a Goldbach certificate there.
- Sparse support audit: 118/119 targets satisfy the algebraic singleton condition; all observed paths singleton. Sixfold source-zero condition held for 112/119 targets.

## 7. Native Lean acceptance tasks

Compile a standalone Mathlib cubic cofactor lemma and exact CRT/odd parity/small-wheel equivalence first. Then map R023 ordered cofactor pairs to native BC15/BC16 first-tail-owner and base-surviving sets, preserving the cubic, square, parity, prime-self and midpoint guards. Host compilation must produce genuine theorem signatures, source hashes and `#print axioms`; only inherited accepted/installed material may be labeled kernel-accepted. No original kernel files or Google Drive documents are modified.

The next analytic obligation is a **noncircular uniform prime-source lower minus upper-cofactor capacity bound**, including controlled LA and the coupled phase remainder. A positive finite run is evidence for a specified range, not a universal proof.

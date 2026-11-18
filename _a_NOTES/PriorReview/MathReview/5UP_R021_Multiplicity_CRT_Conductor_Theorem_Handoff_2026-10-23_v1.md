# R021 — Coupled Wave-Phase: Odd/Even Moment Certificates and Conductor Diagnostics

**Canonical parent** R020C, SHA256 `ec8c2d0b9c4e9ff4eb11e7db98ce6a72f911d605c010699fadc7dcb73e1629ef`. Parent R019C and historical branches remain immutable. Research date 2026-10-23 America/Phoenix. **Status:** new universal exact and one-sided arithmetic inequalities, independent finite checks, Lean staging; pointwise all-even strict margin OPEN.

## 1. Physical source/cofactor carrier

For even E=2M≥6 and z=max(2,⌊E^(1/3)⌋), define **A**={odd prime a:z<a≤M}, **B**={odd semiprime b=pq:M≤b≤E−3, z<p≤q, p,q prime}; each b is counted once with its ordered factors. Define active small primes

`R(E,z) = { odd primes r≤z : r∤E }`.

For any a∈A or b∈B, gcd(a,W)=gcd(b,W)=1 for the full odd primorial W, and all r∣E are automatically harmless for the shifted screen. The **exact violation multiplicity** is

`m_E(n)= #{r∈R : r|(E−n)}`.

Then R020C's core source S0=Σ_{a∈A}1[m_E(a)=0], core semiprime capacity U0=Σ_{b∈B}1[m_E(b)=0]. Prime-self corrections s,u are as in R020C, with 0≤s,u≤π(z)−1. Signed source–capacity exchange is

`S−U = (S0−U0)+(s−u)= |PP|−|SS| ≤ |PP|`.

No Goldbach witness lookup is required for the constructed source/cofactor certificates.

## 2. Sitewise Bonferroni identity, with exact error

Define for integers m,k≥0

`b_k(m)=Σ_{j=0}^{k}(−1)^j binom(m,j)`.

For m≥1, the binomial identity gives `b_k(m)=(−1)^k binom(m−1,k)`; for m=0, `b_k(0)=1`. Therefore, for odd k, `b_k(m)≤1[m=0]`; for even k, `b_k(m)≥1[m=0]`.

For each h≥0 define the *independently computable* signed certificate

`C_h(E)=Σ_{a∈A} b_(2h+1)(m_E(a)) − Σ_{b∈B} b_(2h)(m_E(b)) + s−u`.

Universally,

`C_h(E) ≤ S(E)−U(E) ≤ GoldbachCount(E)`.

The certificate **loss is exact**:

`(S−U)−C_h = Σ_{a∈A,m_E(a)≥2h+2} binom(m_E(a)−1,2h+1)
                + Σ_{b∈B,m_E(b)≥2h+1} binom(m_E(b)−1,2h)`.

For h=2, the fifth/fourth bound is exact except sixfold prime-source and fivefold rough-semiprime cofactor high-collision rows. This states precisely where to seek analytic capacity improvements; no independence or randomness is assumed.

## 3. Wave/Shear CRT progression moments

For j≥1 define `A_j(E)` by summing over each j-element subset D of the active prime set the number of a∈A satisfying `a≡E (mod d_D)` with `d_D=∏_{r∈D}r`; similarly `B_j(E)` for b∈B. Put A_0=|A|, B_0=|B|. CRT compatibility is automatic because the moduli are pairwise distinct active primes, and physical intervals are retained.

The exact moment identity is

`A_j=Σ_{a∈A} binom(m_E(a),j)`, `B_j=Σ_{b∈B}binom(m_E(b),j)`.

Hence

`C_2 = (A_0−A_1+A_2−A_3+A_4−A_5) − (B_0−B_1+B_2−B_3+B_4) +s−u`.

Every moment is a sum of ordinary **prime-in-residue** or **rough-semiprime-in-residue** counts. For sources, a congruence with d>E−z−1 gives zero; for cofactors d>M gives zero, because the complementary endpoint E−b is a positive multiple of d in [3,M]. These are physical CRT truncations, not conjectured distributional statements.

## 4. Product support and exact finite-order criteria

Let κ_R(N) be the maximum number of distinct active primes whose product is at most N (equivalently, use the smallest active primes in increasing order). Since every violated prime divides E−n, for source candidates a>z one has `m_E(a)≤κ_R(E−z−1)`, and for rough semiprimes b≥M one has `m_E(b)≤κ_R(M)`.

If `κ_R(E−z−1)≤2h+1` and `κ_R(M)≤2h`, the R021 certificate C_h equals the exact signed source–capacity difference. In particular the product of the first seven odd primes, **4,849,845**, exceeds 1,200,000, so h=3 (orders 7 and 6) is an exact core exchange for **all even 6≤E≤1,200,000**. This identity is universal over that bounded range; pointwise strict positivity requires an additional numerical or analytic certificate.

## 5. Exact conductor projection and global spectral energy limitation

R020C defines f_E(a)=1[gcd(E−a,W)=1] on (Z/WZ)^×, with α the fraction of admitted unit residues, and `ε=Σ_{χ≠χ0} fhat(χ)(Aχ−Bχ)`.

For a subset `R_low` of the active primes, put `f_low` for the same screen restricted to them, `α_low=∏_{r∈R_low}(r−2)/(r−1)` and `α_high=α/α_low`. The orthogonal projection of the full f onto characters principal at every active prime outside R_low is **exactly** `α_high f_low`. Thus the low-conductor contribution is

`ε_low=α_high [(Σ_A f_low−Σ_B f_low) − α_low(|A|−|B|)]`,

and `ε=ε_low+ε_high` exactly. The L² coefficient mass in the high-prime-support sector is

`Σ_{χ nonprincipal somewhere outside R_low}|fhat(χ)|² = α(1−α_high)`.

**Large-modulus Parseval obstruction.** If `W>E`, all numbers in A∪B occupy distinct unit residues modulo W, and A∩B=∅. Define `V(a)=#{A in residue a}−#{B in residue a}`. Thus V(a)∈{−1,0,1}, `Σ_a V(a)²=P+T` and, by character orthogonality,

`Σ_{χ≠χ0}|Aχ−Bχ|² = φ(W)(P+T)−(P−T)²`.

The *unweighted global Cauchy–Parseval* provider is therefore

`|ε|≤sqrt(α(1−α)[φ(W)(P+T)−(P−T)²])`.

At E=1,000,000, this upper bound is roughly **1.44×10^16 times** the positive R020C main term. It is valid yet numerically ineffective for the desired strict bound. R022 must prove cancellation in the **correlated character-weighted signed sum** (e.g. conductor-specific dispersion) or control the low and high prime-conductor sectors with additional arithmetic structure. The large-modulus result is a limitation of this particular crude global Cauchy estimate, not of Goldbach or the Fourier identity itself.

## 6. Bounded arithmetic verification

Primary: **610 even targets**, comprising all even 6–1200 plus ten selected larger targets through E=1,200,000. All R020C balances, product caps and Bonferroni one-sided floors checked. The fifth/fourth certificate with *exact* self edges is positive on **610/610**; third/second is positive on **608/610**. With conservative worst-case self allowance, fifth/fourth is positive on **609/610** (failure at E=32).

Independent Eratosthenes plus separate ordered prime-product enumeration: **307 targets** through 1,200,000; all primary core populations, signed bounds, product caps and exact collision error formulas agree.

An independent CRT arithmetic-progression enumeration reconstructed **72 separate moments over 15,167 distinct modulus instances** on eight representative targets. At E=1,000,000: source core 8,818; upper core 5,028; source fifth-order count 8,818; upper fourth-order count 5,094. The 66 excess cofactor charges are precisely the fivefold-tail collision credit still to be controlled. Therefore exact signed source margin=3,794, while the fifth/fourth certified margin=3,728.

## 7. R022 closure targets and host Lean acceptance

1. Obtain independent **uniform** lower bounds for the coupled fifth/fourth CRT moment combination C_2(E), or an explicit sufficiently strong finite-conductor approximation with rigorous high-conductor remainder. Event order five accesses moduli up to E (after physical truncation), which is beyond the usual unqualified PNT-in-AP level; keep any distributional hypothesis explicit.
2. Combine low-conductor Wave correlations and the exact high-collision loss, rather than defaulting to the ineffective global Cauchy estimate. Use native BC15/BC16 guarded source and semiprime-capacity carriers.
3. Compile the staged R021 generic combinatorial module and prove typed transport to V72 BC15/BC16, including prime-self boundary cases; inspect all actual `#print axioms` results on the host. The current runtime does not include Lean/lake.
4. Establish positive C_2(E) beyond a computable E0 from an independent analytic inequality and certify the finite complement. Preserve the elementary E=4 case separately.

**Universal strong Goldbach conclusion:** remains an OPEN analytic proof task at this checkpoint.

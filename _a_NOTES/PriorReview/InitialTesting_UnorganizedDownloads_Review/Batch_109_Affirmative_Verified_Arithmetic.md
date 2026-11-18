# Batch 109 — Generic CRT Odd-Root Lifting, Physical-Pair Saturation, and Compensated Capacity

**Project:** 5UP-MUR-Space / ProjectReview / V69 Goldbach capacity.  **Mathematical scope:** universal exact identities and implications for every even integer E≥6 (E=4 has 2+2), plus enumerated finite certificates with explicit target lists.  **Provenance:** Batch 108 archived originals are preserved read-only; Batch 109 records are versioned derivatives.  **Formal status:** staged Lean theorem specifications with numerical verification logged separately; compilation awaits integration in the user's current kernel.

## Principal universal arithmetic results — to infinity

Fix any even **E≥6**, let **z=⌈E^(1/3)⌉**, **H=⌊√(E−3)⌋**, **Q={q prime:z<q≤H}**, and **P_v=∏_{p≤v, p prime}p**. Let **0≤u,w≤z**, **u*=⌊√H⌋**. The Batch 108 owner triples are (q,r,s) with q,s∈Q, q<r≤H an integer, s|(E−qr), (E−qr)/s>H, the two inherited coprimality sieves and exact prime support for resonant fibers.

**Batch 109 parity lift.** The actual double-tail semiprime owner has q,r odd primes. Retain only odd r in the partially sieved triple set, denoted T₁₀₉(E;u,w). For generic q≠s and s∤E, write ρ≡E q⁻¹ (mod s), 0≤ρ<s. The unique odd lift is

\[
\boxed{\rho_{\mathrm{odd}}=\begin{cases}\rho,&\rho\text{ odd},\\\rho+s,&\rho\text{ even}.\end{cases}\qquad r\equiv\rho_{\mathrm{odd}}\pmod{2s}.}
\]

For an inclusive physical interval [L,U], the exact residue count is

\[
\boxed{\left\lfloor\frac{U-\rho_{\mathrm{odd}}}{2s}\right\rfloor-\left\lfloor\frac{L-1-\rho_{\mathrm{odd}}}{2s}\right\rfloor.}
\]

It differs from (U−L+1)/(2s) by strictly less than one. A convenient explicit upper bound is the ceiling of that quotient. The signed floor identity applies to every integer interval, including the empty case after setting its count to zero.

**Two-stage ownership quotient.** Write a=qr, b=E−a. Define the oriented set A₁₀₉={a:(q,r,s)∈T₁₀₉}. Define the unique physical half-carrier image

\[
\boxed{D_{109}^{\mathrm{phys}}(E;u,w)=\bigl|\{\min(a,E-a):a\in A_{109}\}\bigr|.}
\]

Every eligible a and b is odd. The map removes repeated s-owner descriptions and the remaining opposite-orientation repetitions. For oriented anchor multiplicity m(a)≤4, let M(x)≤8 sum multiplicities from both orientations of the physical pair x. Exact finite inclusion–exclusion gives

\[
\boxed{|A_{109}|=\sum_a\sum_{j=1}^{4}(-1)^{j+1}\binom{m(a)}j},\qquad
\boxed{D_{109}^{\mathrm{phys}}=\sum_x\sum_{j=1}^{8}(-1)^{j+1}\binom{M(x)}j}.
\]

Consequently, with RawOdd=|T₁₀₉|,

\[
\boxed{D_{109}^{\mathrm{phys}}\le |A_{109}|\le\mathrm{RawOdd}\le D_{108}},
\]

and each difference is exactly a nonnegative finite capacity correction. Under complete multiplier support u=u*, or complete long-cofactor support w=z, the physical mirror quotient agrees with its oriented image. At (u*,z) it equals the exact long-owner population **N₂,₁^large(E)**.

**Compensated Goldbach capacity.** Retain K(E)=N₂,₁^square(E)+3N₂,₂(E), and define the sharper upper envelope

\[
\boxed{B_{109}^{\mathrm{phys}}(E;u,w)=K(E)+D_{109}^{\mathrm{phys}}(E;u,w)}.
\]

The inherited exact correction C_z=K+N₂,₁^large and Goldbach carrier identity G=L₂−C_z now yield

\[
\boxed{C_z\le B_{109}^{\mathrm{phys}}\le B_{108}},\qquad
\boxed{G(E)\ge L_2(E)-B_{109}^{\mathrm{phys}}(E;u,w)}.
\]

Thus the following conditional theorem holds over the entire even-integer domain E≥6:

\[
\boxed{L_2(E)>B_{109}^{\mathrm{phys}}(E;u,w)\ \Longrightarrow\ G(E)>0.}
\]

At full cutoffs (u*,z), **L₂−B₁₀₉^phys=G** exactly. The physical half-carrier counts representations with both endpoints greater than z; E=4 is handled by 2+2 in the final all-even formulation.

**Explicit lattice bound.** Define h_(q,s)=min(H,⌊(E−s(H+1))/q⌋), and ℓ_(q,s)=max(0,h_(q,s)−q). The parity-lift and the ≤2 resonant-tail-divisor theorem give the target-only capacity ceiling

\[
\boxed{D_{109}^{\mathrm{phys}}(E;u,w)\le
\sum_{\substack{q,s\in Q\\q\ne s,\ s\nmid E}}
\left\lceil\frac{\ell_{q,s}}{2s}\right\rceil
+2\max(|Q|-1,0).}
\]

Every term depends arithmetically on E, the primes through H, and integer divisions. The exact residue-lift floors give the corresponding phase-sensitive generic count. Their multiplicity cancellation is retained by the physical quotient.

## Independently certified finite results

The direct odd-anchor implementation and the independent CRT odd-lift implementation agree at **11,868 cutoff pairs across 512 targets**. The population consists of **508 inherited Batch 108 targets** and **four new stress targets** at 20,000,002, 29,000,002, 41,000,002, and 56,000,002. The separate physical SPF audit visits **36,499,349** half-carrier positions for these four additional targets, and the scalar CRT oracle verifies **13,760** physical-prefix residue counts. Every one of 512 terminal cutoff long-owner counts agrees with the inherited or independently computed physical classification.

For the **508 inherited targets**, the new envelope certifies **500 positive margins already at (u,w)=(0,0)** and moves **seven first successful tested multiplier cutoffs** to earlier positions. Summed predecessor-to-physical zero-wheel reduction is **958,242 count units**, of which **1,767** arise specifically from opposite-orientation mirror collisions.

| Even E | L₂ | K | First successful tested u at w=0 | Positive margin | D₁₀₉^phys(0,0) |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 139 | 0 | 0 | 65 | 74 |
| 100,000 | 913 | 18 | 0 | 101 | 794 |
| 1,000,000 | 6328 | 132 | 3 | 36 | 9041 |
| 2,000,000 | 11248 | 154 | 5 | 1107 | 18021 |
| 5,000,000 | 24457 | 296 | 5 | 170 | 43308 |
| 10,000,000 | 44643 | 567 | 7 | 3677 | 85248 |
| 20,000,002 | 67682 | 813 | 66 | 24022 | 165560 |
| 29,000,002 | 84249 | 1137 | 73 | 22716 | 240554 |
| 41,000,002 | 115288 | 1767 | 80 | 27028 | 340958 |
| 56,000,002 | 150480 | 1647 | 86 | 38214 | 453259 |

For example, at E=100,000 the zero-wheel physical owner count is 794 and L₂−K=895, yielding +101. At E=1,000,000, u=3 yields +36; at E=10,000,000, u=7 yields +3,677. All 512 targets have a positive margin at one of the tested cutoffs, including the terminal multiplier cutoff.

**Finite audit qualification by exact domain:** the 11,868 two-axis combinations are the enumerated set (u,w) in the CSV; large stress targets through 56,000,002 have verified terminal owner counts and physical independent carrier data; the complete set of even targets between sampled stress endpoints belongs to the future bound/certificate research horizon.

## Mathematical relationships to the project

- **5UP Unit and Modular Processions / Track A:** even/odd ray stratification, cube-root synchronization and exact physical-prefix residue counts.
- **MUR mirrored windows / Track B:** the involution a↦E−a, diagonal fixed points, and exact half-carrier projection eliminate orientation duplication.
- **LPF/GPF and semiprime-owner fibers / Track C:** q<r≤H prime-supported anchors, long-cofactor ownership, and multiplicity at most four per oriented anchor.
- **Track BC:** the physical quotient is a capacity contraction applied after the asymmetric CRT sieve; the reduction decomposes into parity, oriented-fiber, and mirror-fiber corrections.
- **Track F:** the compensated signed second-order quantity L₂ and the new envelope produce a uniform conditional Goldbach witness theorem.

## Next constructive closure target

Derive a uniform lower bound L₂(E)≥L_min(E) and a uniform phase-sensitive, physical-quotiented upper bound B₁₀₉^phys(E;u(E),w(E))≤U(E), using target-only cutoffs and explicit E₀. Establish **L_min(E)>U(E)** for every even E≥E₀, then certify 4≤E<E₀ with independently checked finite arithmetic. A natural next batch is **Batch 110 — Uniform Root-Collision Cancellation and Physical-Quotient Capacity Inequality**.

## Source and verification artifacts

The reproducibility ZIP includes the original Batch 108 arithmetic report and CSV snapshots, Batch 109 independent direct/CRT data, physical SPF and residue floor cross-audits, source scripts, logs, numbered findings, and a file-level SHA-256 registry. All files use new versioned output names and preserve earlier archives.

## 50 numbered findings — mathematical domain and method

### PR-109-001 — Cube-ceiling property

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** With z=⌈E^(1/3)⌉, z³≥E and every q∈Q exceeds z.  
**Arithmetic derivation / audit:** Integer cube-root ceiling and tail definition.  
**5UP-MUR application:** 5UP cube-depth boundary, Track A.

### PR-109-002 — Tail-omega bound for endpoints

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every 1≤d<E contains at most two distinct Q-prime divisors.  
**Arithmetic derivation / audit:** Three such factors have product >z³≥E>d.  
**5UP-MUR application:** Track C tail owner limit.

### PR-109-003 — Tail-omega exponent bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every 1≤d<E has at most two prime factors from Q counted with multiplicity.  
**Arithmetic derivation / audit:** Three factors from Q exceed E by their product.  
**5UP-MUR application:** Track C exponent-depth fibers.

### PR-109-004 — Target tail-divisor bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The target-divisor set T_E={s∈Q:s|E} has size at most two.  
**Arithmetic derivation / audit:** Three distinct divisors >z have product >E.  
**5UP-MUR application:** Track B resonance sparsity.

### PR-109-005 — Unique multiplier per q

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For fixed anchor a and q∈Q dividing a, the multiplier r=a/q is unique.  
**Arithmetic derivation / audit:** Integer division with specified divisor q.  
**5UP-MUR application:** Track C semiprime owner rays.

### PR-109-006 — Proper physical parity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every long-owner pair with a=q r and q,r∈Q prime has odd a and odd b=E−a.  
**Arithmetic derivation / audit:** All Q primes exceed z≥2; E is even.  
**5UP-MUR application:** Physical MUR half-carrier.

### PR-109-007 — External-root residue equation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For q,s∈Q, q≠s, and s∤E, s|(E−qr) iff r≡E q⁻¹ (mod s).  
**Arithmetic derivation / audit:** Reduce modulo prime s and invert q.  
**5UP-MUR application:** Track B generic CRT phase.

### PR-109-008 — Unique odd-lift residue

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For an odd prime s, r≡ρ (mod s) with odd r is equivalent to r≡ρ_odd (mod 2s), where ρ_odd=ρ for odd ρ and ρ+s for even ρ.  
**Arithmetic derivation / audit:** CRT on coprime moduli 2 and s.  
**5UP-MUR application:** Track B parity-lift root.

### PR-109-009 — Exact odd physical-prefix floor count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For bounds L≤r≤U, the number r≡ρ_odd (mod 2s) equals ⌊(U−ρ_odd)/(2s)⌋−⌊(L−1−ρ_odd)/(2s)⌋.  
**Arithmetic derivation / audit:** Difference of complete lattice-prefix floor counts over integers.  
**5UP-MUR application:** MUR physical-prefix CRT capacity.

### PR-109-010 — Lattice discrepancy below one

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For a generic lifted root in an integer interval of length ℓ, its root count differs from ℓ/(2s) by strictly less than one.  
**Arithmetic derivation / audit:** Write ℓ=(2s)k+j; full periods give k and the residual interval contributes zero or one.  
**5UP-MUR application:** Track BC deterministic phase capacity.

### PR-109-011 — Generic length-only root ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The number of odd roots in an interval of length ℓ is at most ⌈ℓ/(2s)⌉.  
**Arithmetic derivation / audit:** A residue class meets each 2s-block at most once.  
**5UP-MUR application:** Target-only generic capacity ceiling.

### PR-109-012 — Long-owner root upper endpoint

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Given q,s∈Q and t=(E−qr)/s>H, multiplier r lies below h_qs=min(H,⌊(E−s(H+1))/q⌋).  
**Arithmetic derivation / audit:** Rearrange E−qr≥s(H+1) over positive integers.  
**5UP-MUR application:** Track BC physical interval truncation.

### PR-109-013 — Shared-prime resonance equation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For q=s∈Q, s|(E−qr) is equivalent to s|E.  
**Arithmetic derivation / audit:** Reduce E−qr modulo s.  
**5UP-MUR application:** Track B resonant fiber.

### PR-109-014 — Target-divisor root collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For distinct q,s∈Q with s|E, a prime-supported r satisfying s|(E−qr) equals s.  
**Arithmetic derivation / audit:** The congruence gives s|r; primality of r gives r=s.  
**5UP-MUR application:** Track C resonance exact support.

### PR-109-015 — Exact exceptional population

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Resonance placements are counted by R(E,w)=Σ_(s∈T_E)Σ_(p∈Q,p≠s)[E/s−p>H][gcd(E/s−p,P_w)=1].  
**Arithmetic derivation / audit:** Partition shared-owner and external target-divisor orientations.  
**5UP-MUR application:** Track B/BC exceptional control.

### PR-109-016 — Target-only resonance ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** R(E,w)≤|T_E|·max(|Q|−1,0)≤2 max(|Q|−1,0).  
**Arithmetic derivation / audit:** Bound each divisor fiber by available other tail primes.  
**5UP-MUR application:** Uniform exceptional allowance.

### PR-109-017 — Odd-root subset monotonicity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The odd-multiplier owner triple population is contained in Batch 108 and is monotone decreasing in u and w.  
**Arithmetic derivation / audit:** Intersect the inherited owner set with odd r; enlarged prime-sieve cutoffs give nested subsets.  
**5UP-MUR application:** 5UP modular sieve refinement.

### PR-109-018 — Automatic parity at multiplier cutoff zero

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For the odd-root Batch 109 population, cutoffs u=0 and u=2 select exactly the same triples and physical pairs.  
**Arithmetic derivation / audit:** Every candidate already has odd r, so the factor 2 contributes a redundant small-prime exclusion.  
**5UP-MUR application:** Physical Mod-2 MUR channel.

### PR-109-019 — Oriented anchor projection

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The projection (q,r,s)↦a=qr maps eligible triples to unique oriented anchor integers a.  
**Arithmetic derivation / audit:** Multiply positive integers and retain their physical complement E−a.  
**5UP-MUR application:** Track C single-anchor occupancy.

### PR-109-020 — Oriented fiber multiplicity at most four

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For each oriented a, the number m(a) of eligible triples satisfies 0≤m(a)≤4.  
**Arithmetic derivation / audit:** At most two choices q from a and two choices s from E−a.  
**5UP-MUR application:** Track BC multi-channel fiber limit.

### PR-109-021 — Oriented saturation exact inclusion–exclusion

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The number A(E;u,w) of distinct oriented anchors equals Σ_a[m−C(m,2)+C(m,3)−C(m,4)].  
**Arithmetic derivation / audit:** For m in {0,…,4}, the alternating binomial indicator equals 1 for m>0.  
**5UP-MUR application:** Batch 101 fourth-order compensation bridge.

### PR-109-022 — Oriented first correction identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Raw odd triple count minus oriented saturation equals Σ_a(m(a)−1)_+.  
**Arithmetic derivation / audit:** Partition the triple set into fibers of the map a=qr.  
**5UP-MUR application:** Track C false-owner excess ledger.

### PR-109-023 — Mirrored half-carrier projection

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Mapping every oriented anchor a to x=min(a,E−a) gives a unique physical half-carrier index.  
**Arithmetic derivation / audit:** For E even, the two endpoints share one unordered physical pair; the diagonal maps once.  
**5UP-MUR application:** MUR mirrored window quotient.

### PR-109-024 — Physical multiplicity bounded by eight

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At a half-carrier index x, the combined multiplicity M(x) satisfies 0≤M(x)≤8.  
**Arithmetic derivation / audit:** There are at most two oriented endpoints, each carrying at most four triple incidences.  
**5UP-MUR application:** Track BC physical fiber capacity.

### PR-109-025 — Physical saturation exact inclusion–exclusion

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The unique physical-pair owner count D109phys equals Σ_x Σ_(j=1)^8 (−1)^(j+1) C(M(x),j).  
**Arithmetic derivation / audit:** The alternating binomial sum is 1 for positive multiplicity and 0 for zero multiplicity.  
**5UP-MUR application:** Compensated owner occupancy to infinity.

### PR-109-026 — Mirror collision identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Oriented saturation minus physical saturation equals the number of unordered pairs represented from both orientations.  
**Arithmetic derivation / audit:** Partition the oriented image by x=min(a,E−a), counting one excess for two distinct orientations.  
**5UP-MUR application:** MUR mirror-overlap removal.

### PR-109-027 — Three-stage occupancy inequality

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D109phys(E;u,w)≤A(E;u,w)≤RawOdd(E;u,w)≤D108(E;u,w).  
**Arithmetic derivation / audit:** Three nested image/subset operations: parity filter, oriented projection, physical quotient.  
**5UP-MUR application:** Track BC tighter capacity envelope.

### PR-109-028 — Exact two-stage cancellation budget

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D108−D109phys=(D108−RawOdd)+(RawOdd−A)+(A−D109phys), all terms nonnegative.  
**Arithmetic derivation / audit:** Telescoping identity with inclusion of successive finite populations.  
**5UP-MUR application:** 5UP signed capacity decomposition.

### PR-109-029 — Complete multiplier sieve

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** With u*=⌊√H⌋, any z<r≤H passing the multiplier sieve is prime.  
**Arithmetic derivation / audit:** A composite r≤H has a prime divisor ≤√H, and r>z>u*.  
**5UP-MUR application:** Track A/C LPF terminal support.

### PR-109-030 — Complete long-cofactor sieve

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For H<t<z², t is prime iff gcd(t,P_z)=1.  
**Arithmetic derivation / audit:** A composite t<z² has a prime divisor ≤z; t>H exceeds the small-prime cutoff in active long-owner configurations.  
**5UP-MUR application:** Track C long cofactor ownership.

### PR-109-031 — Single orientation under complete multiplier support

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At u=u*, each admitted physical half-pair has at most one oriented anchor description; hence A=D109phys.  
**Arithmetic derivation / audit:** The anchored endpoint has two prime factors ≤H, whereas a complementary prime long-cofactor endpoint has its second prime factor t>H; these classes have distinct factor ranges.  
**5UP-MUR application:** Exact MUR mirror-overlap cancellation.

### PR-109-032 — Single orientation under complete cofactor support

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At w=z, each admitted physical half-pair has at most one oriented anchor description; hence A=D109phys.  
**Arithmetic derivation / audit:** A prime long cofactor t>H is outside the range of a two-tail-prime anchor whose factors are ≤H.  
**5UP-MUR application:** Track C complement primality rigidity.

### PR-109-033 — Terminal full-cutoff recovery

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D109phys(E;u*,z)=N21large(E).  
**Arithmetic derivation / audit:** Both prime factors of the anchor and the complementary long cofactor are selected exactly, yielding the established N21large physical class.  
**5UP-MUR application:** Track C/BC exact semiprime closure.

### PR-109-034 — Monotone physical cutoff family

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Increasing u and/or w reduces or preserves D109phys.  
**Arithmetic derivation / audit:** Nested triple populations induce nested images under the same half-carrier projection.  
**5UP-MUR application:** Adaptive target-only cutoff calculus.

### PR-109-035 — Fourth-order compensated containment

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** With K=N21square+3N22, C_z=K+N21large≤K+D109phys=:B109phys≤B108.  
**Arithmetic derivation / audit:** Add K to the exact terminal owner injection and the subset bound.  
**5UP-MUR application:** Tracks BC/F compensated capacity.

### PR-109-036 — Physical Goldbach witness certificate

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For all even E≥6 and admissible cutoffs, L₂(E)>B109phys(E;u,w) implies G(E)>0.  
**Arithmetic derivation / audit:** Combine G=L₂−C_z with C_z≤B109phys.  
**5UP-MUR application:** Track F positive prime-pair closure.

### PR-109-037 — Phase-free target-only generic ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At u=w=0, D109phys is at most Σ_(q,s∈Q,q≠s,s∤E)⌈max(0,h_qs−q)/(2s)⌉+2max(|Q|−1,0).  
**Arithmetic derivation / audit:** Use the odd lattice upper bound for generic roots and the exact resonance ceiling.  
**5UP-MUR application:** Track B explicit uniform capacity research.

### PR-109-038 — Complete inherited numerical reconciliation

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** 508 inherited targets have matching direct-anchor and independent CRT counts on all inherited tested cutoffs.  
**Arithmetic derivation / audit:** Compare integer CSV ledger fields and per-target terminal counts.  
**5UP-MUR application:** B108→B109 custody and B/C audits.

### PR-109-039 — Extended target population

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** 512 targets and 11,868 two-axis cutoff rows have independent direct/CRT exact agreement.  
**Arithmetic derivation / audit:** Two independently organized enumerators and the reconciliation script assert equality field-by-field.  
**5UP-MUR application:** ProjectReview bounded arithmetic certificate.

### PR-109-040 — Signed phase floor verification

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** 13,760 nonresonant odd-residue interval records match independent scalar counts.  
**Arithmetic derivation / audit:** Signed integer floor formula crosschecked by direct odd-integer progression enumeration.  
**5UP-MUR application:** Track B CRT phase validation.

### PR-109-041 — New physical-carrier extension

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** Four new targets E=20,000,002; 29,000,002; 41,000,002; 56,000,002 have independent physical counts after 36,499,349 odd-pair visits.  
**Arithmetic derivation / audit:** SPF half-carrier oracle confirms G=L₂−C_z and terminal long-owner recovery.  
**5UP-MUR application:** Track F bounded Goldbach arithmetic.

### PR-109-042 — Zero-wheel certified inheritance

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The improved physical half-carrier envelope gives a strict positive zero-wheel margin on 500 of 508 inherited targets.  
**Arithmetic derivation / audit:** Evaluate L₂−K−D109phys at u=w=0 with independently reconciled integers.  
**5UP-MUR application:** Track BC early capacity certification.

### PR-109-043 — First successful cutoff improvements

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** Seven inherited target cutoffs are improved relative to Batch 108 at w=0.  
**Arithmetic derivation / audit:** Compare first positive tested cutoff at each target in both predecessor and new ledgers.  
**5UP-MUR application:** 5UP adaptive sieve progression.

### PR-109-044 — Measured overlap cancellation

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The inherited zero-wheel bound decreases by 958,242 total count units; 1,767 units arise from physical mirror folding.  
**Arithmetic derivation / audit:** Sum direct predecessor-vs-new ledger differences over 508 inherited targets.  
**5UP-MUR application:** MUR physical and oriented owner overlap.

### PR-109-045 — Target E=100,000

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The physical zero-wheel certificate has L₂=913, K=18, D109phys=794 and strict margin +101.  
**Arithmetic derivation / audit:** Exact finite arithmetic and two-method CRT/anchor reconciliation.  
**5UP-MUR application:** Track BC constructive finite example.

### PR-109-046 — Target E=1,000,000

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The first tested positive w=0 cutoff is u=3, with margin +36.  
**Arithmetic derivation / audit:** Strict arithmetic comparison against the prior first successful u=5.  
**5UP-MUR application:** Track BC adaptive placement.

### PR-109-047 — Target E=10,000,000

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The first tested positive w=0 cutoff is u=7 with margin +3,677.  
**Arithmetic derivation / audit:** Compare the exact saturated population with L₂−K for the prime-7 sieve.  
**5UP-MUR application:** Track F enlarged finite margin.

### PR-109-048 — Target E=56,000,002

**Classification:** BOUNDED ARITHMETIC CERTIFICATION  
**Statement:** The complete multiplier cutoff u*=86 at w=0 yields a positive physical-owner margin +38,214.  
**Arithmetic derivation / audit:** Independent SPF oracle supplies L₂ and K and matches the long-owner terminal count.  
**5UP-MUR application:** High-range physical prefix audit.

### PR-109-049 — Lean kernel handoff

**Classification:** FORMAL HANDOFF  
**Statement:** A staged list of exact Finset operations and theorem specifications is prepared for V69 Tracks B,C,BC,F.  
**Arithmetic derivation / audit:** Translate set membership, finite images, fiber counts, cardinality monotonicity, and signed margin inequalities.  
**5UP-MUR application:** FiberSpace source-isolated integration.

### PR-109-050 — Read-only source custody

**Classification:** PROVENANCE  
**Statement:** Batch 108 arithmetic report, theorem register, handoff, CSV source ledgers and independent audit scripts are included as hashed snapshots.  
**Arithmetic derivation / audit:** SHA-256 source registry and zipped archive validation preserve source provenance.  
**5UP-MUR application:** ProjectReview immutable research history.


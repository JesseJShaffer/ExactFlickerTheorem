# Batch 109 — Universal and Conditional Arithmetic Theorem Register

**Domain:** even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), Q={primes z<q≤H}, 0≤u,w≤z, u*=floor_sqrt(H). E=4 has 2+2.  **Status:** exact arithmetic derivations with infinite quantified domains; V69 Lean formalization targets are staged independently.

## Universal theorem statements, derivations and project relations

### PR-109-001 — Cube-ceiling property

**Statement (to infinity).** With z=⌈E^(1/3)⌉, z³≥E and every q∈Q exceeds z.

**Proof.** Integer cube-root ceiling and tail definition.

**Project relationship.** 5UP cube-depth boundary, Track A.

### PR-109-002 — Tail-omega bound for endpoints

**Statement (to infinity).** Every 1≤d<E contains at most two distinct Q-prime divisors.

**Proof.** Three such factors have product >z³≥E>d.

**Project relationship.** Track C tail owner limit.

### PR-109-003 — Tail-omega exponent bound

**Statement (to infinity).** Every 1≤d<E has at most two prime factors from Q counted with multiplicity.

**Proof.** Three factors from Q exceed E by their product.

**Project relationship.** Track C exponent-depth fibers.

### PR-109-004 — Target tail-divisor bound

**Statement (to infinity).** The target-divisor set T_E={s∈Q:s|E} has size at most two.

**Proof.** Three distinct divisors >z have product >E.

**Project relationship.** Track B resonance sparsity.

### PR-109-005 — Unique multiplier per q

**Statement (to infinity).** For fixed anchor a and q∈Q dividing a, the multiplier r=a/q is unique.

**Proof.** Integer division with specified divisor q.

**Project relationship.** Track C semiprime owner rays.

### PR-109-006 — Proper physical parity

**Statement (to infinity).** Every long-owner pair with a=q r and q,r∈Q prime has odd a and odd b=E−a.

**Proof.** All Q primes exceed z≥2; E is even.

**Project relationship.** Physical MUR half-carrier.

### PR-109-007 — External-root residue equation

**Statement (to infinity).** For q,s∈Q, q≠s, and s∤E, s|(E−qr) iff r≡E q⁻¹ (mod s).

**Proof.** Reduce modulo prime s and invert q.

**Project relationship.** Track B generic CRT phase.

### PR-109-008 — Unique odd-lift residue

**Statement (to infinity).** For an odd prime s, r≡ρ (mod s) with odd r is equivalent to r≡ρ_odd (mod 2s), where ρ_odd=ρ for odd ρ and ρ+s for even ρ.

**Proof.** CRT on coprime moduli 2 and s.

**Project relationship.** Track B parity-lift root.

### PR-109-009 — Exact odd physical-prefix floor count

**Statement (to infinity).** For bounds L≤r≤U, the number r≡ρ_odd (mod 2s) equals ⌊(U−ρ_odd)/(2s)⌋−⌊(L−1−ρ_odd)/(2s)⌋.

**Proof.** Difference of complete lattice-prefix floor counts over integers.

**Project relationship.** MUR physical-prefix CRT capacity.

### PR-109-010 — Lattice discrepancy below one

**Statement (to infinity).** For a generic lifted root in an integer interval of length ℓ, its root count differs from ℓ/(2s) by strictly less than one.

**Proof.** Write ℓ=(2s)k+j; full periods give k and the residual interval contributes zero or one.

**Project relationship.** Track BC deterministic phase capacity.

### PR-109-011 — Generic length-only root ceiling

**Statement (to infinity).** The number of odd roots in an interval of length ℓ is at most ⌈ℓ/(2s)⌉.

**Proof.** A residue class meets each 2s-block at most once.

**Project relationship.** Target-only generic capacity ceiling.

### PR-109-012 — Long-owner root upper endpoint

**Statement (to infinity).** Given q,s∈Q and t=(E−qr)/s>H, multiplier r lies below h_qs=min(H,⌊(E−s(H+1))/q⌋).

**Proof.** Rearrange E−qr≥s(H+1) over positive integers.

**Project relationship.** Track BC physical interval truncation.

### PR-109-013 — Shared-prime resonance equation

**Statement (to infinity).** For q=s∈Q, s|(E−qr) is equivalent to s|E.

**Proof.** Reduce E−qr modulo s.

**Project relationship.** Track B resonant fiber.

### PR-109-014 — Target-divisor root collapse

**Statement (to infinity).** For distinct q,s∈Q with s|E, a prime-supported r satisfying s|(E−qr) equals s.

**Proof.** The congruence gives s|r; primality of r gives r=s.

**Project relationship.** Track C resonance exact support.

### PR-109-015 — Exact exceptional population

**Statement (to infinity).** Resonance placements are counted by R(E,w)=Σ_(s∈T_E)Σ_(p∈Q,p≠s)[E/s−p>H][gcd(E/s−p,P_w)=1].

**Proof.** Partition shared-owner and external target-divisor orientations.

**Project relationship.** Track B/BC exceptional control.

### PR-109-016 — Target-only resonance ceiling

**Statement (to infinity).** R(E,w)≤|T_E|·max(|Q|−1,0)≤2 max(|Q|−1,0).

**Proof.** Bound each divisor fiber by available other tail primes.

**Project relationship.** Uniform exceptional allowance.

### PR-109-017 — Odd-root subset monotonicity

**Statement (to infinity).** The odd-multiplier owner triple population is contained in Batch 108 and is monotone decreasing in u and w.

**Proof.** Intersect the inherited owner set with odd r; enlarged prime-sieve cutoffs give nested subsets.

**Project relationship.** 5UP modular sieve refinement.

### PR-109-018 — Automatic parity at multiplier cutoff zero

**Statement (to infinity).** For the odd-root Batch 109 population, cutoffs u=0 and u=2 select exactly the same triples and physical pairs.

**Proof.** Every candidate already has odd r, so the factor 2 contributes a redundant small-prime exclusion.

**Project relationship.** Physical Mod-2 MUR channel.

### PR-109-019 — Oriented anchor projection

**Statement (to infinity).** The projection (q,r,s)↦a=qr maps eligible triples to unique oriented anchor integers a.

**Proof.** Multiply positive integers and retain their physical complement E−a.

**Project relationship.** Track C single-anchor occupancy.

### PR-109-020 — Oriented fiber multiplicity at most four

**Statement (to infinity).** For each oriented a, the number m(a) of eligible triples satisfies 0≤m(a)≤4.

**Proof.** At most two choices q from a and two choices s from E−a.

**Project relationship.** Track BC multi-channel fiber limit.

### PR-109-021 — Oriented saturation exact inclusion–exclusion

**Statement (to infinity).** The number A(E;u,w) of distinct oriented anchors equals Σ_a[m−C(m,2)+C(m,3)−C(m,4)].

**Proof.** For m in {0,…,4}, the alternating binomial indicator equals 1 for m>0.

**Project relationship.** Batch 101 fourth-order compensation bridge.

### PR-109-022 — Oriented first correction identity

**Statement (to infinity).** Raw odd triple count minus oriented saturation equals Σ_a(m(a)−1)_+.

**Proof.** Partition the triple set into fibers of the map a=qr.

**Project relationship.** Track C false-owner excess ledger.

### PR-109-023 — Mirrored half-carrier projection

**Statement (to infinity).** Mapping every oriented anchor a to x=min(a,E−a) gives a unique physical half-carrier index.

**Proof.** For E even, the two endpoints share one unordered physical pair; the diagonal maps once.

**Project relationship.** MUR mirrored window quotient.

### PR-109-024 — Physical multiplicity bounded by eight

**Statement (to infinity).** At a half-carrier index x, the combined multiplicity M(x) satisfies 0≤M(x)≤8.

**Proof.** There are at most two oriented endpoints, each carrying at most four triple incidences.

**Project relationship.** Track BC physical fiber capacity.

### PR-109-025 — Physical saturation exact inclusion–exclusion

**Statement (to infinity).** The unique physical-pair owner count D109phys equals Σ_x Σ_(j=1)^8 (−1)^(j+1) C(M(x),j).

**Proof.** The alternating binomial sum is 1 for positive multiplicity and 0 for zero multiplicity.

**Project relationship.** Compensated owner occupancy to infinity.

### PR-109-026 — Mirror collision identity

**Statement (to infinity).** Oriented saturation minus physical saturation equals the number of unordered pairs represented from both orientations.

**Proof.** Partition the oriented image by x=min(a,E−a), counting one excess for two distinct orientations.

**Project relationship.** MUR mirror-overlap removal.

### PR-109-027 — Three-stage occupancy inequality

**Statement (to infinity).** D109phys(E;u,w)≤A(E;u,w)≤RawOdd(E;u,w)≤D108(E;u,w).

**Proof.** Three nested image/subset operations: parity filter, oriented projection, physical quotient.

**Project relationship.** Track BC tighter capacity envelope.

### PR-109-028 — Exact two-stage cancellation budget

**Statement (to infinity).** D108−D109phys=(D108−RawOdd)+(RawOdd−A)+(A−D109phys), all terms nonnegative.

**Proof.** Telescoping identity with inclusion of successive finite populations.

**Project relationship.** 5UP signed capacity decomposition.

### PR-109-029 — Complete multiplier sieve

**Statement (to infinity).** With u*=⌊√H⌋, any z<r≤H passing the multiplier sieve is prime.

**Proof.** A composite r≤H has a prime divisor ≤√H, and r>z>u*.

**Project relationship.** Track A/C LPF terminal support.

### PR-109-030 — Complete long-cofactor sieve

**Statement (to infinity).** For H<t<z², t is prime iff gcd(t,P_z)=1.

**Proof.** A composite t<z² has a prime divisor ≤z; t>H exceeds the small-prime cutoff in active long-owner configurations.

**Project relationship.** Track C long cofactor ownership.

### PR-109-031 — Single orientation under complete multiplier support

**Statement (to infinity).** At u=u*, each admitted physical half-pair has at most one oriented anchor description; hence A=D109phys.

**Proof.** The anchored endpoint has two prime factors ≤H, whereas a complementary prime long-cofactor endpoint has its second prime factor t>H; these classes have distinct factor ranges.

**Project relationship.** Exact MUR mirror-overlap cancellation.

### PR-109-032 — Single orientation under complete cofactor support

**Statement (to infinity).** At w=z, each admitted physical half-pair has at most one oriented anchor description; hence A=D109phys.

**Proof.** A prime long cofactor t>H is outside the range of a two-tail-prime anchor whose factors are ≤H.

**Project relationship.** Track C complement primality rigidity.

### PR-109-033 — Terminal full-cutoff recovery

**Statement (to infinity).** D109phys(E;u*,z)=N21large(E).

**Proof.** Both prime factors of the anchor and the complementary long cofactor are selected exactly, yielding the established N21large physical class.

**Project relationship.** Track C/BC exact semiprime closure.

### PR-109-034 — Monotone physical cutoff family

**Statement (to infinity).** Increasing u and/or w reduces or preserves D109phys.

**Proof.** Nested triple populations induce nested images under the same half-carrier projection.

**Project relationship.** Adaptive target-only cutoff calculus.

### PR-109-035 — Fourth-order compensated containment

**Statement (to infinity).** With K=N21square+3N22, C_z=K+N21large≤K+D109phys=:B109phys≤B108.

**Proof.** Add K to the exact terminal owner injection and the subset bound.

**Project relationship.** Tracks BC/F compensated capacity.

### PR-109-036 — Physical Goldbach witness certificate

**Statement (to infinity).** For all even E≥6 and admissible cutoffs, L₂(E)>B109phys(E;u,w) implies G(E)>0.

**Proof.** Combine G=L₂−C_z with C_z≤B109phys.

**Project relationship.** Track F positive prime-pair closure.

### PR-109-037 — Phase-free target-only generic ceiling

**Statement (to infinity).** At u=w=0, D109phys is at most Σ_(q,s∈Q,q≠s,s∤E)⌈max(0,h_qs−q)/(2s)⌉+2max(|Q|−1,0).

**Proof.** Use the odd lattice upper bound for generic roots and the exact resonance ceiling.

**Project relationship.** Track B explicit uniform capacity research.

## Conditional Goldbach certificate

For every even E≥6 and admissible u,w, the universal arithmetic implication is

\[L_2(E)>B_{109}^{\mathrm{phys}}(E;u,w)\implies G(E)>0.\]

At u=u* and w=z, the capacity identity is exact: B109phys=C_z, hence L2−B109phys=G. All finite arithmetic audit values are reported in the main 50-finding document.

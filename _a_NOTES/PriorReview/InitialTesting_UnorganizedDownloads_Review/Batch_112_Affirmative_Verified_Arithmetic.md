# Batch 112 — Placement-Sensitive Short/Long Edge Dispersion and Constructive Collision Collapse

**Project:** 5UP-MUR-Space / 5iBER · Goldbach physical capacity · Tracks A, B, C, BC, F  
**Checkpoint:** October 16, 2026 · Batch 111 → Batch 112  
**Arithmetic scope:** exact statements for every even E≥6 satisfying the explicitly stated carrier guards; E=4 is represented by 2+2.  
**Evidence:** universal arithmetic derivations, universal conditional implications, bounded exact computations, independent direct/CRT/dual-root audits, and staged Lean specifications.  
**Custody:** predecessor source bytes preserved. New math checkpoint stored under `ProjectReview/MathReview`.

## Principal universal theorem — constructive collision-collapse sieve

For nonempty Q let q₀=min Q. With q₁ the second smallest element when it exists, put

\[
 u_\dagger(E)=\left\lfloor\frac{H}{q_0}\right\rfloor,
 \qquad
 u_T(E)=\left\lfloor\frac{H}{q_1}\right\rfloor\quad (|Q|\ge2).
\]

The cubic frontier implies `H<z²`, `u_T≤u†<√H` when `|Q|≥2` (and the one-tail-prime case has CT=N4=0 at every cutoff).

**Universal collision-collapse theorem:** for every even E≥6 with Q nonempty, every `u†≤u≤z` and `0≤w≤z`,

\[
 \boxed{C_T(E;u,w)=C_X(E;u,w)=N_4(E;u,w)=0,\quad D(E;u,w)=A_1(E;u,w)-C_S(E;u,w).}
\]

**Proof.** Every endpoint with both a short owner q and a long owner s admits `d=mqs`, `s<q`, `3≤m<z`, and `ms≤H<mq`. Thus `m≤floor(H/s)≤u†`. Since every retained short description contains multiplier `r=ms`, the sieve through u† screens its nonunit divisor m. Every opposite-orientation collision requires a mixed endpoint, so CX=0. Every double-short pair admits `d=mq₁q₂` with `q₁<q₂`, `m≥3` odd and `m q₂≤H`, so `m≤floor(H/q₂)≤u_T≤u†`. Both descriptions are screened when u≥u_T, giving CT=N4=0. Finally substitute in the inherited exact identity `D=A1−CS−CT−CX+N4`.

**Complementary universal theorem:** for every even E≥6 and `0≤u≤z`, at `w=z`,

\[
\boxed{C_S=C_X=N_4=0,\qquad D=A_1-C_T.}
\]

Every double-long endpoint has `b=n s₁s₂`, where `s₁<s₂∈Q`, `n` is odd, `3≤n<z` and `n s₁>H`. The cofactor sieve through z screens a prime factor of n. The mixed endpoints necessary for opposite-orientation collisions also contain such a nonunit multiplier. Combining both cutoffs yields `D(E;u,z)=A1(E;u,z)` whenever `u≥u†`.

## Universal positive-margin implication

For all admissible even E and cutoffs u,w, retain the Batch 101–111 exact carrier identity and compensated envelope:

\[
G(E)=L_2(E)-C_z(E),\qquad C_z(E)\le K(E)+D(E;u,w),\qquad K=N_{2,1}^{\mathrm{square}}+3N_{2,2}.
\]

Consequently, for `u≥u†`,

\[
\boxed{L_2(E)>K(E)+A_1(E;u,w)-C_S(E;u,w)\Longrightarrow G(E)>0.}
\]

At the orthogonal full cofactor cutoff `w=z`, this becomes the exact single-description sufficient criterion `L2>K+A1`. All formulas use the restricted physical half-carrier; the base representation E=4 is 2+2.

## Exact dual root structure of the remaining shared-short population

For each long-owner pair `s₁<s₂` in Q, an occupied long endpoint is `b=n s₁s₂` with odd `3≤n<z` and `n s₁>H`. Set `a=E-b`, and select a short prime q∈Q dividing a with `q<r=a/q≤H`, r odd. Preserve `gcd(n,P_w)=gcd(r,P_u)=1` and require r prime on any exceptional branch (`q=sᵢ` or `sᵢ|E`). Each admissible quadruple `(s₁,s₂,n,q)` contributes exactly one shared-short edge; the complete sum is CS.

For an external short prime `q∉{s₁,s₂}`, the CRT equation is

\[
\boxed{n\equiv E(s_1s_2)^{-1}\pmod q.}
\]

Since `1≤n<z<q`, this residue has at most one positive multiplier in the physical prefix. When `q∈{s₁,s₂}`, divisibility is exactly the resonance condition `q|E`, and the prime-r exception remains explicit. The short-dual CRT relation is the direct arithmetic bridge to V71-C5 inverse/resonance and C7 species-cofactor intervals.

## Independent bounded arithmetic certifications

- Inherited Batch 111 census: 512 even targets and 4,059 cutoff rows. Exactly 3,078 rows lie above the first cutoff uT and 2,995 at or above u†; all obey the corresponding zero-incidence identities.
- Full complementary cutoff: 1,024 inherited w=z rows each have `CS=CX=N4=0`.
- Fresh selected-target census: 7 even targets, 105 cutoff settings, 210 method-tagged direct/CRT records and 2,310 matched scalar fields. 20 factorization checks plus 9 independently organized dual-root checks agree.
- Adaptive prime-cutoff grid: 72 rows on four high targets, including positive +714 at E=56,000,002, u=29,w=0, compared with the complete multiplier cutoff u*=86.

| E | u† | u*=floor(sqrt(H)) | L2 | K | D(u†,0) | Signed margin L2−K−D |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 9 | 139 | 0 | 51 | +88 |
| 100,000 | 5 | 17 | 913 | 18 | 423 | +472 |
| 1,000,000 | 9 | 31 | 6,328 | 132 | 4,293 | +1,903 |
| 2,000,000 | 11 | 37 | 11,248 | 154 | 7,826 | +3,268 |
| 5,000,000 | 12 | 47 | 24,457 | 296 | 18,717 | +5,444 |
| 10,000,000 | 14 | 56 | 44,643 | 567 | 33,916 | +10,160 |
| 56,000,002 | 19 | 86 | 150,480 | 1,647 | 161,555 | -12,722 |

The signed margin records the value of the arithmetic certificate at the specified cutoff; the cutoff may be increased through admissible prime thresholds to construct a positive margin. The source CSV preserves each exact target and cutoff.

## Relationship to other 5UP-MUR mechanisms

**5UP/LPF/GPF:** q₀ and q₁ are tail-support bounds; the small cofactor multiplier m gives an LPF witness behind double-short or mixed ownership. **MUR half-carrier:** the physical-key projection identifies reflected descriptions exactly once. **Track C:** the short/long decomposition distinguishes owner fibers from prime-exponent depth and keeps native PrimeEX roles. **Track BC:** the second-order edge partition collapses when a provably bounded multiplier is sieved. **Track F:** the compensated Goldbach lower capacity is separated from a rigorously upper-bounded anti-shield population. **V71:** C5 cofactor modular inversion, C6 exact interval transport and C7 exact cofactor species intervals provide accepted staged native interfaces. This Batch 112 theorem is an arithmetic handoff for the next C8/native capacity bridge, with Lean compilation and axiom acceptance to be performed on the receiving host.

## Current LedgerLog checkpoint

Reviewed `LedgerLog/2026-10-16` and its relevant October 15 predecessor. The current host receipt records **C7 accepted staged: 113/113 permitted-foundation core axiom reports and four consumer reports**, eleven source hashes matched, peak process-group PSS 6.763 GiB, protected V70 installed parent preserved. C5 and C6 are also host accepted staged. The October 16 handoff specifies C8 as the next cofactor sieve / physical shield budget operation. See [C5 acceptance](https://drive.google.com/file/d/1GFhySgKs6gfhwPpjqkJKqHUkaXf5m8xL/view), [C6 acceptance](https://drive.google.com/file/d/1j5FQT6Hq9hEUyY9Du4auwbUopMs3NCJ0/view), [C7 acceptance](https://drive.google.com/file/d/1Qq7jWDL79pceOYcJ1Wx6xfKUrt06IHW-/view), and [C7 interval handoff](https://drive.google.com/file/d/1hRHEQoZmQ7YRgfWV5vo1aZ8fNx2l9iJS/view).

## Next exact proof target — Batch 113

Build a **quantitative residual-single-owner envelope after collision collapse**: bound `A1−CS` using explicit q,s CRT occupancy, signed physical-prefix floor terms, and native C7 upper/lower cofactor intervals. Obtain target-only functions `u(E),w(E)`, a proven lower bound `Lmin(E)≤L2(E)`, and a proven upper bound `Umax(E)≥K(E)+D(E;u,w)` with `Lmin(E)>Umax(E)` for every even E≥E0, then independently certify 4≤E<E0. The signed finite margins guide testing; the universal implications remain the established arithmetic framework.

## Evidence lineage

The read-only basis is [Batch 111 report](https://drive.google.com/file/d/1USFhPgNCIk6zr8CaTpeXfSWD0KnisnYN/view) and [Batch 111 archive](https://drive.google.com/file/d/1iO0PRf03A0gxxhoWSw8W8u5Bd3sLA_yN/view), including the exact physical spectrum and edge census. Reproducibility scripts, numeric rows, complete hashes, and the LedgerLog read references appear in the accompanying Batch 112 ZIP registry. Calculations run within the established bounded-resource profile and preserve all predecessor bytes.

---

## Fifty numbered findings

### PR-112-001 — Cubic frontier control

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `E≤z³` and every tail prime is strictly greater than `z`.  
**Arithmetic derivation / audit:** Ceiling cube root and definition of Q.  
**5UP-MUR relationship:** A3.8 canonical cubic frontier / Track A.  

### PR-112-002 — Quadratic height separation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `H<z²` for every even `E≥6`.  
**Arithmetic derivation / audit:** `H²≤E−3≤z³−3<z⁴` for `z≥2`.  
**5UP-MUR relationship:** V71-C4 cutoff and short multiplier horizon.  

### PR-112-003 — Endpoint tail-prime depth

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Every `0<d<E` has at most two Q-prime factors counted with multiplicity.  
**Arithmetic derivation / audit:** Three Q-prime factors multiply to a number `>z³≥E`.  
**5UP-MUR relationship:** PrimeEX / Track C owner depth.  

### PR-112-004 — First tail prime

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When `Q` is nonempty, `q₀=min Q` satisfies `q₀>z>sqrt(H)`.  
**Arithmetic derivation / audit:** The quadratic separation gives `z²>H`.  
**5UP-MUR relationship:** Constructive target-only cutoff.  

### PR-112-005 — Second tail prime

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When `|Q|≥2`, `q₁` is the second smallest tail prime, and `q₁>q₀`.  
**Arithmetic derivation / audit:** Ordering of a finite set of primes.  
**5UP-MUR relationship:** Double-short owner disappearance cutoff.  

### PR-112-006 — Constructive total-collision cutoff

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `Q≠∅`, `u†=floor(H/q₀)` is a nonnegative integer less than `z`.  
**Arithmetic derivation / audit:** `q₀>z` and `H<z²` yield `H/q₀<z`.  
**5UP-MUR relationship:** Track BC explicit cutoff construction.  

### PR-112-007 — Shorter-than-complete multiplier horizon

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `u†<sqrt(H)` and `u†≤u*=floor(sqrt(H))`.  
**Arithmetic derivation / audit:** `q₀>sqrt(H)` implies `H/q₀<sqrt(H)`.  
**5UP-MUR relationship:** Earlier structural collapse than full prime multiplier sieve.  

### PR-112-008 — Double-short cutoff

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `|Q|≥2`, `uT=floor(H/q₁)≤u†`; when `|Q|≤1`, `CT=N4=0` for every cutoff.  
**Arithmetic derivation / audit:** `q₁≥q₀`; double-short owners require two Q primes.  
**5UP-MUR relationship:** Two-stage collision hierarchy.  

### PR-112-009 — Disjoint short/long labels

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `0<d<E`, `S(d)={q∈Q:q|d, q<d/q≤H}` and `T(d)={s∈Q:s|d,d/s>H}` are disjoint.  
**Arithmetic derivation / audit:** The same quotient cannot simultaneously be ≤H and >H.  
**5UP-MUR relationship:** V71-C7 exact cofactor interval guards.  

### PR-112-010 — Mixed-owner factorization

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** If `q∈S(d)` and `s∈T(d)`, then `d=mqs` with odd `1≤m<z` on an odd physical endpoint.  
**Arithmetic derivation / audit:** Tail depth two, `qs>z²`, `d<E≤z³`, parity.  
**5UP-MUR relationship:** Track C factor-owner geometry.  

### PR-112-011 — Mixed-owner ordering

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For mixed owners, `s<q` and `q<ms≤H<mq`.  
**Arithmetic derivation / audit:** Divide `d=mqs` respectively by q and s, and combine the short/long inequalities.  
**5UP-MUR relationship:** Physical short/long orientation rigidity.  

### PR-112-012 — Mixed-owner nonunit multiplier

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For mixed owners on an odd endpoint, `m≥3`.  
**Arithmetic derivation / audit:** `m=1` would give `q<ms=s<q`; oddness excludes 2.  
**5UP-MUR relationship:** Small-prime obstruction witness.  

### PR-112-013 — Mixed-owner multiplier upper bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** A mixed owner has `3≤m≤floor(H/s)≤u†`.  
**Arithmetic derivation / audit:** Its short cofactor is `ms≤H` and `s≥q₀`.  
**5UP-MUR relationship:** Constructive containment of all cross orientations.  

### PR-112-014 — Mixed-owner sieve elimination

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** If `u≥u†`, a retained triple cannot use an endpoint with both S and T ownership.  
**Arithmetic derivation / audit:** The associated odd short multiplier r is divisible by m>1; m has a prime factor ≤m≤u.  
**5UP-MUR relationship:** Track BC first-owner sieve closure for mixed endpoints.  

### PR-112-015 — Cross-orientation collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `CX(E;u,w)=0` for `u†≤u≤z` and any `0≤w≤z`.  
**Arithmetic derivation / audit:** Both orientations would require an endpoint that is simultaneously short and long.  
**5UP-MUR relationship:** MUR mirror-quotient collision elimination.  

### PR-112-016 — Double-short factorization

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Two short owners `q<q′` of an odd endpoint imply `d=mqq′`, `m` odd, `m≥3`, `m q′≤H`.  
**Arithmetic derivation / audit:** The two short-owner cofactor bounds, cubic frontier and parity.  
**5UP-MUR relationship:** Track C semiprime fibers.  

### PR-112-017 — Double-short multiplier bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `m≤floor(H/q′)≤uT` for every double-short owner.  
**Arithmetic derivation / audit:** `q′≥q₁` and `m q′≤H`.  
**5UP-MUR relationship:** Exact finite placement horizon.  

### PR-112-018 — Shared-long edge collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `CT(E;u,w)=0` when `u≥uT` and `0≤w≤z`.  
**Arithmetic derivation / audit:** The pair of short descriptions contains composite multipliers `m q` and `m q′`, and a factor of m is sieved.  
**5UP-MUR relationship:** Elimination of the shared-long collision contribution.  

### PR-112-019 — Four-owner collapse at first threshold

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `N4(E;u,w)=0` when `u≥uT`.  
**Arithmetic derivation / audit:** Every 2×2 four-owner rectangle contains a shared-long edge.  
**5UP-MUR relationship:** Track BC fourth-order correction.  

### PR-112-020 — Total collision-collapse identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `u†≤u≤z`, `CT=CX=N4=0` and `D=A1−CS`.  
**Arithmetic derivation / audit:** Combine the two disappearance lemmas with the exact B111 edge identity.  
**5UP-MUR relationship:** Exact physical-quotient capacity.  

### PR-112-021 — Remaining fiber spectrum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At `u≥u†`, physical owner-fiber multiplicities belong to `{0,1,2}`, and each double fiber contributes one CS edge.  
**Arithmetic derivation / audit:** B110 spectrum {0,1,2,4} and CT=CX=N4=0.  
**5UP-MUR relationship:** Track C unique physical first-owner accounting.  

### PR-112-022 — Reduced degree-one/two count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `u≥u†`, `A1=N1+2CS` and `D=N1+CS`.  
**Arithmetic derivation / audit:** Count descriptions and physical keys in single and double fibers.  
**5UP-MUR relationship:** Explicit first-owner and overlap decomposition.  

### PR-112-023 — Positive capacity implication after collapse

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement / domain:** For `u†≤u≤z`, `L2>K+A1−CS ⇒ G>0`.  
**Arithmetic derivation / audit:** `C_z≤K+D=K+A1−CS` and `G=L2−C_z`.  
**5UP-MUR relationship:** Goldbach Track F positive-carrier criterion.  

### PR-112-024 — Double-long endpoint species

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Two distinct long owners `s₁<s₂` of odd b give unique `b=n s₁s₂` with odd `1≤n<z`.  
**Arithmetic derivation / audit:** Tail depth two and `b<E≤z³`.  
**5UP-MUR relationship:** V71-C7 physical mixed semiprime intervals.  

### PR-112-025 — Double-long multiplier nonunit

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For two long owners, `n s₁>H`, hence `n≥3`.  
**Arithmetic derivation / audit:** The second long cofactor is `b/s₂=n s₁>H≥s₁`; parity excludes 2.  
**5UP-MUR relationship:** Small cofactor exclusion in the complementary endpoint.  

### PR-112-026 — Full cofactor wheel excludes double-long

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At `w=z`, an endpoint with two distinct long owners has `gcd(b,P_z)>1`.  
**Arithmetic derivation / audit:** `3≤n<z` divides b and has a prime factor ≤z.  
**5UP-MUR relationship:** V71-C7 double-long interval pruning.  

### PR-112-027 — Shared-short edge collapse at full cofactor wheel

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `CS(E;u,z)=0` for every admissible u.  
**Arithmetic derivation / audit:** Every shared-short edge chooses two long owners of one complementary endpoint.  
**5UP-MUR relationship:** Complementary MUR cofactor sieve.  

### PR-112-028 — Cross-orientation collapse at full cofactor wheel

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `CX(E;u,z)=0` for every admissible u.  
**Arithmetic derivation / audit:** An opposite-orientation pair needs an endpoint with mixed S/T ownership; that endpoint has a nonunit n<z when used as a long endpoint.  
**5UP-MUR relationship:** Physical mirrored endpoint sieve.  

### PR-112-029 — Four-owner collapse at full cofactor wheel

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** `N4(E;u,z)=0` for every admissible u.  
**Arithmetic derivation / audit:** Four-owner fibers contain a complementary endpoint with two long tail owners.  
**5UP-MUR relationship:** Track BC fourth-order elimination.  

### PR-112-030 — Full-wheel residual identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At `w=z`, `D=A1−CT` for every u.  
**Arithmetic derivation / audit:** `CS=CX=N4=0` in the inherited exact edge decomposition.  
**5UP-MUR relationship:** Complementary to the multiplier-side collapse.  

### PR-112-031 — Double-full collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `u≥u†` and `w=z`, `CS=CT=CX=N4=0`, hence `D=A1`.  
**Arithmetic derivation / audit:** Intersect both orthogonal sieve disappearance theorems.  
**5UP-MUR relationship:** No physical-fiber duplicate adjustment at this cutoff.  

### PR-112-032 — Double-full positive criterion

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement / domain:** For `u†≤u≤z` and `w=z`, `L2>K+A1⇒G>0`.  
**Arithmetic derivation / audit:** Use the double-full identity in the compensated Goldbach carrier inequality.  
**5UP-MUR relationship:** Lean-ready conditional Track F theorem.  

### PR-112-033 — Exact shared-short factorization sum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** CS equals the count of `(s₁<s₂,n,q)` with `sᵢ,q∈Q`, `n` odd, `1≤n<z`, `n s₁>H`, `b=n s₁s₂<E`, `a=E−b`, `q|a`, `q<r=a/q≤H`, `r` odd, `gcd(n,P_w)=gcd(r,P_u)=1`, and prime r whenever `q∈{s₁,s₂}` or `sᵢ|E`.  
**Arithmetic derivation / audit:** Pair each shared-short edge with the two distinct long owners and its unique short q; the factor n is unique by division.  
**5UP-MUR relationship:** Track C exact owner sums / C7 native cofactor cells.  

### PR-112-034 — Dual external cofactor root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When `q∉{s₁,s₂}`, the shared-short q-divisibility test is exactly `n≡E(s₁s₂)⁻¹ (mod q)`.  
**Arithmetic derivation / audit:** Invert the product of two distinct Q primes modulo q.  
**5UP-MUR relationship:** V71-C5 modular inverse bridge.  

### PR-112-035 — Unique short cofactor root in cubic prefix

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For fixed external `(s₁,s₂,q)`, at most one `1≤n<z` solves the dual CRT root.  
**Arithmetic derivation / audit:** The modulus q exceeds z, so the prefix contains at most one residue representative.  
**5UP-MUR relationship:** Constructive root-placement capacity.  

### PR-112-036 — Shared-factor resonance branch

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** If `q∈{s₁,s₂}`, `q|(E−n s₁s₂)` holds exactly when `q|E`, and the retained prime-r guard remains active.  
**Arithmetic derivation / audit:** The product n s₁s₂ is divisible by q for every n.  
**5UP-MUR relationship:** V71-C5 same-prime resonance and prime-self exceptions.  

### PR-112-037 — Double-short external CRT root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For fixed `q₁<q₂` and external `s`, `s|(E−m q₁q₂)` is equivalent to `m≡E(q₁q₂)⁻¹ (mod s)`.  
**Arithmetic derivation / audit:** All three primes are distinct, making the product invertible modulo s.  
**5UP-MUR relationship:** Track BC shared-long collision root placement.  

### PR-112-038 — Unique double-short root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For fixed `(q₁,q₂,s)`, at most one positive `m<z` satisfies that congruence.  
**Arithmetic derivation / audit:** External tail modulus s exceeds z.  
**5UP-MUR relationship:** Uniform one-root-per-triple upper principle.  

### PR-112-039 — Parity-lifted root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Each external odd modulus q and residue n₀ mod q has a unique odd lift mod 2q.  
**Arithmetic derivation / audit:** One of n₀ and n₀+q is odd.  
**5UP-MUR relationship:** 5UP modular progression / physical odd carrier.  

### PR-112-040 — Prime-floor cutoff equivalence

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** If `u_eff` is the greatest prime ≤u† (or 0 when none exists), then `P_{u_eff}=P_{u†}` and every retained owner population agrees at both cutoffs.  
**Arithmetic derivation / audit:** Products over primes depend only on the primes at or below the chosen integer cutoff.  
**5UP-MUR relationship:** Reduced cutoff input for practical Lean certificates.  

### PR-112-041 — Sieve monotonicity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For `u≤u′` and `w≤w′`, the retained triple and physical-key sets satisfy the respective subset inclusions, so `D(E;u′,w′)≤D(E;u,w)`.  
**Arithmetic derivation / audit:** Each new prime test adds an exclusion; projection preserves subset inclusion.  
**5UP-MUR relationship:** Constructive adaptive-cutoff search.  

### PR-112-042 — Finite inherited total-collapse audit

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Exactly 2,995 of 4,059 inherited Batch 111 rows lie at or above u†; each has CT=CX=N4=0.  
**Arithmetic derivation / audit:** Recompute z,H,Q and the cutoff for every archived row, then inspect its independently reconciled edge fields.  
**5UP-MUR relationship:** B111→B112 reproducible source continuity.  

### PR-112-043 — Finite inherited early-collapse audit

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Exactly 3,078 inherited rows lie at or above uT; each has CT=N4=0.  
**Arithmetic derivation / audit:** Recompute the second tail prime and the double-short cutoff for all 512 target groups.  
**5UP-MUR relationship:** Two-stage overlap closure.  

### PR-112-044 — Finite full-cofactor collapse audit

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Exactly 1,024 inherited rows use w=z; every one has CS=CX=N4=0.  
**Arithmetic derivation / audit:** Arithmetic recheck of w against exact cube-root cutoff and the archived edge census.  
**5UP-MUR relationship:** Independent complementary wheel validation.  

### PR-112-045 — Independent novel-cutoff census

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Seven selected even targets have 105 distinct cutoff rows, verified by two triple enumerators (210 method-tagged rows; 2,310 compared scalar fields).  
**Arithmetic derivation / audit:** Enumerate by q,r with factorization and by q,s with modular odd roots; reconcile each exact physical owner fiber.  
**5UP-MUR relationship:** Audit of new cutoffs absent from B111.  

### PR-112-046 — Independent shared-short factor oracle

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Twenty selected rows have exact factorization/oriented-owner shared-short counts, and 9 additional rows agree through the dual modular-root method.  
**Arithmetic derivation / audit:** Double-long factorization with n s₁s₂, and separate unique-residue n mod q enumeration.  
**5UP-MUR relationship:** C7 cofactor species × C5 inverse root validation.  

### PR-112-047 — Adaptive cutoff stress certificate

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** At E=56,000,002 the first positive tested prime cutoff in the 0≤u≤86, w=0 grid is u=29, with L2=150,480, K=1,647, A1=180,849, CS=32,730 and certified margin +714.  
**Arithmetic derivation / audit:** Exact CRT-triple enumeration on the physical half-carrier and the collapsed identity D=A1−CS.  
**5UP-MUR relationship:** Constructive finite capacity at a cutoff below the complete u*=86.  

### PR-112-048 — Seven-target collapse census

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** At u=u† and w=0 the selected margins are +88 (10,000), +472 (100,000), +1,903 (1,000,000), +3,268 (2,000,000), +5,444 (5,000,000), +10,160 (10,000,000), and −12,722 (56,000,002).  
**Arithmetic derivation / audit:** Two independent enumerations and exact archived L2/K source fields.  
**5UP-MUR relationship:** Shows structural collapse and residual-owner variation explicitly.  

### PR-112-049 — Ledger and formal source custody

**Classification:** SOURCE CUSTODY  
**Statement / domain:** October 16 LedgerLog current accepted staged V71 checkpoint is C7, with 113/113 core reports and four importing consumers; V70 remains the protected installed parent; C8 is the next planned stage.  
**Arithmetic derivation / audit:** Read the C5/C6/C7 host acceptance handoffs, native species interval bridge, and preserved Batch 111 sources.  
**5UP-MUR relationship:** Receiving kernel update for staged B112 bridge.  

### PR-112-050 — Lean and next threshold handoff

**Classification:** DEFINED METHOD  
**Statement / domain:** Stage exact short/long cutoff, mixed owner exclusion, full-cofactor collapse, dual CRT root, physical occupancy and conditional capacity interfaces; next derive independent Lmin(E), Umax(E) and a target-only cutoff giving Lmin>Umax above a specified E0.  
**Arithmetic derivation / audit:** Provide proof skeletons and testable finite conditions in the accompanying Lean handoff, preserving all accepted module hashes.  
**5UP-MUR relationship:** Track C/BC/F → V71 C8/A6.8b/A6.11a continuation.  


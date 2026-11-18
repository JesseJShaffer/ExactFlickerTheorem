# 5UP Goldbach Living Theorem Registry — R009

**Revision:** R009 | **Parent:** R008 (immutable SHA256 `782ccb675dacebc8064e2dc21bf0753bbfafd4fb862f429bac9c61781d4b884d`) | **Records:** 265

## Mathematical advance: two-sided processed owner ledger

For E=2M≥6, T_b is the properly self-prime-rescued odd physical carrier. All sets share target E, carrier T_b and the actual proper prime divisibility cuts.

Let L_p={x∈T_b: p prime, p<x, p|x}, U_q={x∈T_b:q prime,q<E−x,q|E−x}, with p≤floor sqrt M, q≤floor sqrt(E−3).

For cutoffs cL,cU let L_done and U_done be unions of those hit sets for primes ≤ cutoffs. Set R=T_b\(L_done∪U_done). The processed overlap J_processed=L_done∩U_done is a certified double-composite credit.

**Exact signed equation**: |R|=|T_b|−|L_done|−|U_done|+|J_processed|.

Define L_tail=Σ_{p>cL}|R∩L_p| and U_tail=Σ_{q>cU}|R∩U_q| on the same residual R. Then the universal sound certificate is

**B_two(E,b,cL,cU)=|R|−L_tail−U_tail ≤ GoldbachPairs(E)**.

Increasing either processed prime stage, or increasing the lower properly rescued Prefix cutoff, cannot decrease B_two. Completing both stages gives exact Goldbach pair count; it does NOT prove that the count is positive.

**C12/C13 warning:** Processed overlap may be larger than C13 restricted semiprime credit. C13 counted credit injects only with actual cubic, phase, common coordinate and TailClear/owner guards, and its ProofFix1 host status remains pending in reviewed receipts.

## Independent arithmetic checks

Primary: 54,000 configurations over 1,004 even targets; 24,006 stage monotonicity and 5,002 Prefix monotonicity comparisons. Independent trial-factorization: 1,603 configurations over 229 targets.

At E=10000, b=5, cL=31, cU=43, certificate B=105 vs 127 actual prime pairs. At E=50000 b=5 cL=cU=11, B=-612, so no uniform positivity for that fixed parameter choice.

## R009 additions (all older records preserved unchanged)

### GBC-R009-0001 — Exact physical lower proper-prime strike catalog
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** For lower odd x∈T_b(M), composite x iff ∃odd prime p with p≤⌊√M⌋, p<x and p∣x. Define L_p(T_b) by this predicate.
**Derivation or proof obligation:** Composite implies least prime divisor p≤√x≤√M and p<x; conversely a proper prime divisor proves composite. Primality of witness endpoints is not an input to L_p counts.
**Dependencies:** GBC-R008-0014, GBC-R008-0010
**Sources:** KR-F3, R009-PRIMARY

### GBC-R009-0002 — Exact physical upper proper-prime strike catalog
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** For upper y=E−x odd ≥3 with x∈T_b, composite y iff ∃odd prime q≤⌊√(E−3)⌋, q<y and q∣y. Define U_q(T_b).
**Derivation or proof obligation:** Least-factor proof on y≤E−3 and converse proper-divisor implication.
**Dependencies:** GBC-R008-0014, GBC-R008-0015
**Sources:** KR-G3, R009-PRIMARY

### GBC-R009-0003 — Processed lower strikes as a clipped finite union
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** Given cutoff c_L, L_done= ⋃_{p≤c_L}L_p(T_b) with p in the lower owner catalog. L_done⊆X_b=T_b∩lowerComposite.
**Derivation or proof obligation:** All included hits have a proper lower prime divisor; no assumption that the union is first-owner disjoint.
**Dependencies:** GBC-R009-0001, GBC-R008-0011
**Sources:** R009-PRIMARY

### GBC-R009-0004 — Processed upper strikes as a clipped finite union
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** Given cutoff c_U, U_done=⋃_{q≤c_U}U_q(T_b) with q in upper owner catalog. U_done⊆Y_b=T_b∩upperComposite.
**Derivation or proof obligation:** All included hits certify composite upper y; preserve q<y even when q divides E.
**Dependencies:** GBC-R009-0002, GBC-R008-0011
**Sources:** R009-PRIMARY

### GBC-R009-0005 — Joint residual after two-sided stage elimination
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** R_{b,cL,cU}=T_b\(L_done∪U_done). Its elements have no processed proper prime divisor on either endpoint.
**Derivation or proof obligation:** Definition and Finset.sdiff membership, including physical E=2M clipping.
**Dependencies:** GBC-R009-0003, GBC-R009-0004
**Sources:** R009-PRIMARY

### GBC-R009-0006 — Processed two-sided collision credit
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** J_processed=L_done∩U_done⊆J_b^*=T_b∩CC. Every x in J_processed has composite lower and upper endpoints.
**Derivation or proof obligation:** Intersection of two certified proper-hit sets: each predicate includes strict proper primality p<x, q<E−x. This is not equal to C13 J.
**Dependencies:** GBC-R009-0003, GBC-R009-0004, GBC-R008-0011
**Sources:** R009-PRIMARY, V71-C13-HANDOFF

### GBC-R009-0007 — Exact processed overlap cardinality identity
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** |R|=|T_b|−|L_done|−|U_done|+|J_processed|, signed over ℤ.
**Derivation or proof obligation:** Since L_done,U_done⊆T_b, cardinality of complement of finite union and inclusion-exclusion. Credit counts DISTINCT physical coordinates.
**Dependencies:** GBC-R009-0005, GBC-R009-0006
**Sources:** R009-PRIMARY

### GBC-R009-0008 — Remaining bad points are covered by unprocessed proper owners
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** For x∈R: if x or E−x is composite, then x∈L_p for some p>cL OR x∈U_q for some q>cU.
**Derivation or proof obligation:** Full owner catalogs cover every composite endpoint by least prime factor; R avoids all processed primes.
**Dependencies:** GBC-R009-0001, GBC-R009-0002, GBC-R009-0005
**Sources:** R009-PRIMARY

### GBC-R009-0009 — Residual-only lower proper-prime tail charge
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** L_tail = Σ_{p in lower owner catalog, p>cL} |R∩L_p(T_b)|. This is a valid upper bound on the number of residual lower composites not already processed.
**Derivation or proof obligation:** Union bound restricted to the common two-sided residual R; do not use an unfiltered full wheel count.
**Dependencies:** GBC-R009-0008, GBC-R009-0005
**Sources:** R009-PRIMARY

### GBC-R009-0010 — Residual-only upper proper-prime tail charge
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** U_tail=Σ_{q in upper owner catalog, q>cU}|R∩U_q(T_b)|; analogous upper-composite residual cap.
**Derivation or proof obligation:** Keep q proper endpoint, resonant multiple strikes allowed on composite lower carriers. No prime-source singleton substitution.
**Dependencies:** GBC-R009-0008, GBC-R009-0005, GBC-R008-0020
**Sources:** R009-PRIMARY

### GBC-R009-0011 — Two-sided residual-only strictly sound Goldbach lower certificate
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** B_two(E,b,cL,cU)=|R|−L_tail−U_tail ≤ G(E), signed arithmetic, for every even E≥6.
**Derivation or proof obligation:** G=|R\remainingBad|; remainingBad⊆∪unprocessed lower and upper hits; union bound and full Goldbach membership. No Goldbach witness count used in B computation.
**Dependencies:** GBC-R009-0007, GBC-R009-0008, GBC-R009-0009, GBC-R009-0010, GBC-R008-0012
**Sources:** R009-PRIMARY, KR-G3

### GBC-R009-0012 — Local stage-refinement identity
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** On adding owner hit H to the processed union, R_new=R_old\H. The revised certificate difference is the sum, over other unprocessed owner hits, of their lost residual intersections, and is nonnegative.
**Derivation or proof obligation:** Because  |R_old|−|R_new|=|R_old∩H| cancels exactly the removed own tail charge. For any other q, its hit-count can only decrease when R shrinks.
**Dependencies:** GBC-R009-0011, GBC-R009-0005
**Sources:** R009-PRIMARY

### GBC-R009-0013 — Two-sided owner-stage monotonicity
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** If cL≤cL′ and cU≤cU′ then B_two(E,b,cL,cU)≤B_two(E,b,cL′,cU′).
**Derivation or proof obligation:** Iterate preceding single-owner refinement in both upper/lower catalogs. No monotonicity of raw occupancy by itself is assumed.
**Dependencies:** GBC-R009-0012
**Sources:** R009-PRIMARY, R009-SECONDARY

### GBC-R009-0014 — Rescued Prefix monotonicity for residual-only certificate
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** If b≤b′ then B_two(E,b,cL,cU)≤B_two(E,b′,cL,cU), with fixed owner catalogs and stage cutoffs.
**Derivation or proof obligation:** T_b′⊆T_b and every removed x has a proper small-prime divisor in lower catalog (so its contribution to current residual-tail signed sum is nonpositive unless already processed). Thus deleting x cannot lower the bound.
**Dependencies:** GBC-R009-0011, GBC-R008-0010, GBC-R009-0001
**Sources:** R009-PRIMARY, R009-SECONDARY

### GBC-R009-0015 — Complete owner stages evaluate exact witness count
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** If cL≥⌊√M⌋ and cU≥⌊√(E−3)⌋ then L_tail=U_tail=0 and B_two=|R|=G(E).
**Derivation or proof obligation:** Full lower and upper proper-divisor sieve; no statement of positive G follows without separate witness argument.
**Dependencies:** GBC-R009-0011, GBC-R009-0008
**Sources:** R009-PRIMARY

### GBC-R009-0016 — Strict positivity extraction without target-witness assumption
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_CONDITIONAL
**Statement:** For any b,cL,cU, B_two(E,b,cL,cU)≥1 implies that E has a prime pair.
**Derivation or proof obligation:** Since B_two≤G(E) and G(E) is a nonnegative integer, a strictly positive lower bound certifies a Goldbach witness.
**Dependencies:** GBC-R009-0011, GBC-FIN-0005
**Sources:** KR-G3, R009-PRIMARY

### GBC-R009-0017 — Disjoint paired first-owner credit ledger
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** Each x∈J_processed may be assigned the least processed proper lower prime p and least processed proper upper prime q; distinct (p,q) cells partition J_processed.
**Derivation or proof obligation:** Uniqueness of min prime divisor. This is a physical first-owner pair partition; arbitrary C13 square/mixed species are a separate refinement.
**Dependencies:** GBC-R009-0006, GBC-R008-0022
**Sources:** KR-F4, V71-C13-HANDOFF

### GBC-R009-0018 — First-owner double strike cells admit physical congruence representation
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** For each owner pair (p,q), x lies on lower zero ray mod p and mirrored upper zero ray x≡E (mod q), plus parity, clipped interval, and earlier-owner exclusions.
**Derivation or proof obligation:** The residue intersection is necessary; equivalence also needs strict proper endpoint and minimal-owner predicates. Do not infer arbitrary phase independence.
**Dependencies:** GBC-R009-0017, GBC-OP-0024
**Sources:** KR-F1, R009-PRIMARY

### GBC-R009-0019 — Euclidean Wave–Shear occupancy in each clipped raw owner ray
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** For integers a,L,H and d≥1 with L≤H, # {x∈[L,H]:x≡a(mod d)} = ⌊(H−a)/d⌋−⌊((L−1)−a)/d⌋ using signed floor division, and quotient/remainder carry is exact.
**Derivation or proof obligation:** Physical interval counting; this does not imply uniform nonclustering once earlier-owner or Prefix filters are imposed.
**Dependencies:** GBC-R009-0018, GBC-OP-0028
**Sources:** KR-F1, KR-G4

### GBC-R009-0020 — Guarded native C13 credit embeds into processed owner-pair credit
**Status:** NATIVE_SIGNATURE_AND_HOST_PENDING | **Kind:** SOURCE_CONDITIONAL_BRIDGE
**Statement:** If a counted C13 coordinate R has physical x=M−R∈T_b, composite endpoints, native owner p≤cL and q≤cU with proper-divisor and all cubic/period/TailClear guards, then x∈J_processed.
**Derivation or proof obligation:** Requires source-level Lean membership and owner bridge. Under b≤z and p,q>z, x∈T_b by R008, but C13 host acceptance still pending.
**Dependencies:** GBC-R008-0025, GBC-R009-0017, GBC-R009-0006
**Sources:** V71-C13-HANDOFF, V71-C13-REPAIR-R007

### GBC-R009-0021 — Processed paired-owner credit strictly larger in scope than C13 candidate species
**Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED | **Kind:** UNIVERSAL_EXACT
**Statement:** J_processed may include double composites with three or more prime factors on an endpoint, or C13 TailClear-rejected semiprimes, without asserting equality to native J.
**Derivation or proof obligation:** Pure proper-divisor overlap at fixed processed cutoffs; E=234,x=91 owner pair 7,11 can be in J_processed although C13 rejects by TailClear.
**Dependencies:** GBC-R009-0006, GBC-R008-0026, GBC-R009-0020
**Sources:** R009-SECONDARY, V71-C13-HANDOFF

### GBC-R009-0022 — Native Raw/Qstar/K compatibility retains coordinate guards
**Status:** NATIVE_SIGNATURE_CHECK_REQUIRED | **Kind:** OPEN_TYPED_NATIVE_CROSSWALK
**Statement:** No equality Raw=T_b, Q*=primeSources or K=prime-source resonant hits is claimed. To reuse native C12 floors require x=M−R parity, clipping, common M,z, self-prime, and resonant/composite-lower memberships.
**Derivation or proof obligation:** Source C12 acceptance is isolated staging. R009 generic stage can be composed only through a genuinely proved native injection on a single carrier.
**Dependencies:** GBC-R008-0027, GBC-R008-0028, GBC-R009-0011
**Sources:** V71-C12-ACCEPTED, KR-G4

### GBC-R009-0023 — Native C12 restoration and two-sided count are different lower floors
**Status:** NATIVE_COMPOSITION_NOT_PROVED | **Kind:** SOURCE_STATUS_RECONCILIATION
**Statement:** C12 CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery is accepted internally; B_two is a separate signed physical residual certificate, not a direct algebraic substitute for the native Raw/Q*/J envelope.
**Derivation or proof obligation:** A V71 theorem consumer must prove aligned carriers and signs before importing both estimates.
**Dependencies:** GBC-R008-0029, GBC-R009-0022
**Sources:** V71-C12-ACCEPTED

### GBC-R009-0024 — C13 ProofFix1 acceptance remains unverified in latest checked daily ledger
**Status:** SOURCE_PREPARED_HOST_PENDING | **Kind:** CUSTODY_STATUS
**Statement:** C13 ProofFix1 shows source repair and expected 234 core and 6 consumer checks; no actual accepted host receipt was found in checked Oct16 LedgerLog.
**Derivation or proof obligation:** Do not promote C13 without completed host logs/compiled artifacts and permitted-foundation axiom results.
**Dependencies:** GBC-R008-0025
**Sources:** V71-C13-REPAIR-R007

### GBC-R009-0025 — R009 54000 deterministic certificate trials
**Status:** PRIMARY_PASSED | **Kind:** FINITE_EVIDENCE
**Statement:** Primary sieve/SPF oracle verifies 1,004 even targets, 54,000 proper-divisor certificate configurations, 24,006 stage monotonic and 5,002 Prefix monotonic comparisons.
**Derivation or proof obligation:** Includes E=10000 and E=100000 explicit finite positive margins; all checks compare independently to actual prime pairs post hoc.
**Dependencies:** GBC-R009-0011, GBC-R009-0013, GBC-R009-0014
**Sources:** R009-PRIMARY

### GBC-R009-0026 — R009 independent 1603 explicit divisor census
**Status:** SECONDARY_PASSED | **Kind:** FINITE_EVIDENCE
**Statement:** Secondary independent trial-division oracle verifies 229 even targets and 1,603 configurations, with E18 resonance and E234 TailClear exclusions.
**Derivation or proof obligation:** Implementation does not import primary SPF decomposition; no inference to unbounded E.
**Dependencies:** GBC-R009-0011, GBC-R009-0021
**Sources:** R009-SECONDARY

### GBC-R009-0027 — Fixed small two-sided stages need not yield positive margins
**Status:** FINITE_NEGATIVE_CERTIFICATE | **Kind:** COUNTEREXAMPLE_TO_OVERSTRONG_MARGIN
**Statement:** At E=50000,b=5,cL=cU=11, the sound certificate is -612 while G(E)=450; a uniform positive margin for such a fixed stage is false.
**Derivation or proof obligation:** Exact bounded counterexample to universal stage-11 positivity, not a Goldbach counterexample.
**Dependencies:** GBC-R009-0011, GBC-R009-0025
**Sources:** R009-PRIMARY

### GBC-R009-0028 — R010 independent all-even strict envelope remains open
**Status:** NOT_PROVED | **Kind:** OPEN_UNIFORM_STRICT_MARGIN
**Statement:** To exclude every countercase, choose stage/cutoff parameters and prove B_two(E,b(E),cL(E),cU(E))≥1 by independent analytic/native Wave-Shear/owner bounds for all E≥E0, then finite-check [4,E0).
**Derivation or proof obligation:** Finite success, exact identities, C12 acceptance, and C13 staged research do not establish this universal strict inequality.
**Dependencies:** GBC-R009-0016, GBC-R009-0022, GBC-R009-0027, GBC-R008-0034
**Sources:** KR-G4, V71-C13-HANDOFF

## Inheritance and limitations
- Previous 237 theorem records and 55 source entries preserved verbatim in successor JSON.
- Latest KernelReview S02-08G4: 269/541 sources; read-only, no fresh Lean build.
- V71 C12 ProofFix1 host accepted in isolated staging; V71 C13 ProofFix1 source-prepared and no accepted host receipt in checked daily folder.
- R009 standalone Mathlib-first adapter staged without Lean compilation. The native Raw/Q*/K/J membership bridge and all-even positive margin are open.

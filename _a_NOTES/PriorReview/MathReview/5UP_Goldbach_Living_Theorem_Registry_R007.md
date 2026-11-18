# Living Goldbach Theorem Registry — R007

**Parent R006 SHA-256:** `2f590628373223e6c51d3df7510e2e7a19f4462ac5fa9574e9df34c4b0dcea5d`  
**R007 SHA-256:** `23c12ee22bb24c933f6e9702b93892e372b1fd5191e98d8deafdd9c35a845cc6`  
**Cumulative records:** 202 (173 immutable + 29 additions), 52 sources.  
**Status:** Exact arithmetic and conditional hypotheses; NO new host Lean compilation; NO proof of global Goldbach strict margin.

## Mathematical summary

R007 adds an exact prime-self-corrected Prefix mask inside the physical odd lower interval. Its nonresonant upper-owner tail count is clipped by both the Prefix and already-processed raw divisibility. Resonant owners remain exact 0/1 source bits. The resulting hybrid B_(b,J) is a valid Goldbach lower bound monotone in both b and J.

**Carrier warning:** Native V71 C13 credit J is composite/composite. The R006/R007 source-first carrier P has prime lower endpoints. C13 credits are not gains in the P-only bound. An aligned all-odd signed bridge is mandatory before adding them.

## Audit results

Primary: 804 targets, 19074 cutoff/stage certificates, 84306 tail-cap validations, 22548 stage checks. Secondary: 135 targets and 3198 configurations. No failures.

## New mathematical records

### GBC-R007-0001 — Physical odd lower source partition

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** O_M={x odd:3≤x≤M} is disjoint union P_M ⊔ C_M, where P_M contains exactly prime x and C_M contains exactly composite x.

**Proof or retained obligation:** Odd x≥3 is either prime or composite, with disjoint predicates; finite partition gives |O|=|P|+|C|.

**Dependencies:** GBC-R006-0001, GBC-R005-0002

**Sources:** KR-F3

### GBC-R007-0002 — C13 native credit has composite lower endpoint

**Kind:** SOURCE_REPORTED_CONDITIONAL | **Evidence:** SOURCE_PREPARED_NOT_HOST_ACCEPTED

**Statement:** On the admissible C13 cubic frontier, every lower coordinate L in the counted native J credit satisfies L=p*ℓ with prime p≤ℓ and p≥3, so L composite.

**Proof or retained obligation:** Source-prepared C13 uses ordered semiprime endpoints and unique proper owner; requires C13 native cubic and owner hypotheses for transfer.

**Dependencies:** GBC-R007-0001, GBC-R005-0018

**Sources:** V71-C13-HANDOFF

### GBC-R007-0003 — Native resonant K lower coordinate is composite

**Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY

**Statement:** The accepted C12 native resonant remainder K consists of composite lower endpoints on the aligned physical cofactor carrier, not prime lower sources.

**Proof or retained obligation:** C12 host-accepted statement; cannot identify K with unrestricted q|E source-prime singleton without typed carrier map.

**Dependencies:** GBC-R007-0001, GBC-R005-0018

**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS

### GBC-R007-0004 — Prime-source disjointness from native composite credits

**Kind:** UNIVERSAL_CONDITIONAL | **Evidence:** OPEN_TYPED_CARRIER_MAPPING

**Statement:** After a proved common-lower-coordinate embedding, the R006 prime lower-source subcarrier has empty intersection with C13 J composite/composite credits and C12 composite-lower K.

**Proof or retained obligation:** Prime and composite predicates exclude one another. This is a conditional cross-carrier statement: maps and cutoff alignment must be proved.

**Dependencies:** GBC-R007-0001, GBC-R007-0002, GBC-R007-0003

**Sources:** V71-C13-HANDOFF, V71-C12-ACCEPTED

### GBC-R007-0005 — Do not add native J credit into a source-first budget

**Kind:** FORMALIZATION_GATE | **Evidence:** OPEN_FULL_CARRIER_SIGNED_BRIDGE

**Statement:** The R006 source-prime Goldbach certificate has no composite lower rows to credit; native J is a composite/composite overlap correction in a larger physical carrier and cannot simply be added to B_J.

**Proof or retained obligation:** The physical owner ledger must first partition the full carrier and track signed contributions and boundary identities. Otherwise a numeric transfer may double count or have no defined injection.

**Dependencies:** GBC-R007-0004, GBC-R006-0028

**Sources:** V71-C13-HANDOFF, KR-F3

### GBC-R007-0006 — Small-prime Prefix wheel for an odd source

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** W_b=∏{s:3≤s≤b and s prime}; gcd(x,W_b)=1 precisely when no odd prime s≤b divides x.

**Proof or retained obligation:** Prime-power-free product and elementary divisibility; b below 3 gives W_b=1. The mask is arithmetic, not primality.

**Dependencies:** GBC-OP-0009, GBC-R007-0001

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0007 — Prime-self-rescued Prefix physical carrier

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** T_b(M)={odd x∈[3,M]:(x prime and x≤b) OR gcd(x,W_b)=1}. This is a finite sieve over the actual physical lower interval.

**Proof or retained obligation:** Prime-self rows are restored before computing a physical upper-owner cap; no translation to an unphysical full CRT period.

**Dependencies:** GBC-R007-0006, GBC-R006-0001

**Sources:** PR-REBASE, R007-PRIMARY-AUDIT

### GBC-R007-0008 — Prefix retains every prime lower source

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** P_M⊆T_b(M) for every b≥0.

**Proof or retained obligation:** If prime x≤b, self-exception; if x>b, no prime≤b can divide x, hence coprime.

**Dependencies:** GBC-R007-0007, GBC-R006-0001

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0009 — Prefix-cutoff refinement is nested

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For b≤c, P_M⊆T_c(M)⊆T_b(M).

**Proof or retained obligation:** A composite rejected by b remains rejected by c; a prime is retained for both, possibly transferring from gcd-safe to the self-exception term.

**Dependencies:** GBC-R007-0008

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0010 — Complete Prefix up to the source square root

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For b≥floor(sqrt(M)), T_b(M)=P_M.

**Proof or retained obligation:** Every odd composite x≤M has a prime divisor≤sqrt(x)≤sqrt(M) and cannot be a prime-self row. This is an exact sieve but uses cutoff as large as square root.

**Dependencies:** GBC-R007-0007, GBC-R007-0008

**Sources:** R007-SECONDARY-AUDIT

### GBC-R007-0011 — Self-prime correction is necessary

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** The plain gcd-only Prefix may omit genuine prime lower sources x≤b; the self-prime union restores them exactly.

**Proof or retained obligation:** For E=10, source prime 3 participates in 3+7, yet gcd(3,3*5)≠1.

**Dependencies:** GBC-R007-0007, GBC-REL-0016

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0012 — Factorial anchor resets the lower-residue Prefix

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** If W_b|A (for example b! for integer b≥3), then x=jA+r implies gcd(x,W_b)=gcd(r,W_b); for x>b the Prefix condition is a function of r alone.

**Proof or retained obligation:** Residue fibers are synchronized while quotient j moves; the x≤b prime-self exceptions are separately checked.

**Dependencies:** GBC-R007-0006, GBC-OP-0008

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0013 — Upper-owner affine shear in anchored coordinates

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For x=jA+r, q|E-x iff j*A+r≡E (mod q). If q|A this reduces to r≡E (mod q); for prime q∤A the j-phase has exact period q.

**Proof or retained obligation:** Euclidean reduction; q∤A has invertible A mod q, but the physical interval may clip the cycle, and no global phase equidistribution is asserted.

**Dependencies:** GBC-R007-0012, GBC-R006-0012

**Sources:** WV-REF, KR-F1

### GBC-R007-0014 — Physically clipped raw odd upper-owner hits

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** R_q(E)={odd x∈[3,M]:q|(E-x)} for odd prime q in Q_E; q hits any lower prime source only inside this set.

**Proof or retained obligation:** Native target and source physically fixed; the count is finite and equivalent to exact quotient plus residual boundary-bit formulas in R006.

**Dependencies:** GBC-R006-0013, GBC-R007-0001

**Sources:** KR-F2, R007-PRIMARY-AUDIT

### GBC-R007-0015 — Processed-stage raw obstruction union

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** D_J(E)=⋃_{r∈J}R_r(E), and the R006 exact remaining prime sources satisfy S_J=P_M\D_J.

**Proof or retained obligation:** Intersections with P_M turn unrestricted raw divisibility into exact prime-source hits; the prime-source side is never replaced by whole O_M.

**Dependencies:** GBC-R007-0014, GBC-R006-0017

**Sources:** KR-F3, R007-PRIMARY-AUDIT

### GBC-R007-0016 — Nonresonant Prefix-censored tail cap

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For q∈Q_E\J with q∤E, U_{q,b,J}=|R_q∩(T_b\D_J)|. The true unprocessed q hits inside S_J are a subset.

**Proof or retained obligation:** P_M⊆T_b and S_J=P_M\D_J imply H_q∩S_J⊆R_q∩(T_b\D_J).

**Dependencies:** GBC-R007-0008, GBC-R007-0014, GBC-R007-0015

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0017 — Resonant source cap is an exact bit

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For q∈Q_E\J with q|E, U_{q,b,J}=1[q∈S_J]=|H_q∩S_J|; independent of cutoff b.

**Proof or retained obligation:** R006 resonant singleton H_q={q} and the source stage definition give exact 0/1 occupancy.

**Dependencies:** GBC-R006-0009, GBC-R007-0015

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0018 — Hybrid Prefix and first-owner certificate

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** B_{b,J}(E)=|S_J|−Σ_{q∈Q_E\J}U_{q,b,J} (integer). For every cutoff b and stage J⊆Q_E, B_{b,J}≤|G(E)|.

**Proof or retained obligation:** Remaining blocked sources in S_J form union of H_q∩S_J; union bound and U_{q,b,J}≥|H_q∩S_J| prove the inequality.

**Dependencies:** GBC-R007-0016, GBC-R007-0017, GBC-R006-0006

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0019 — R006 is the b=0 unprocessed-tail baseline

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** At J=∅ and b=0, R007 B_{0,∅}=R006 bare physical phase/resonance bound. For any J, B_{0,J}≥R006 B_J because R007 deletes raw odd rows already struck by J.

**Proof or retained obligation:** T_0=O_M; nonresonant cap is old odd cap minus already-struck raw rows; resonant cap 0/1≤the old one.

**Dependencies:** GBC-R007-0018, GBC-R006-0019

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0020 — Monotonicity under Prefix refinement

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For b≤c and any fixed J, B_{c,J}(E)≥B_{b,J}(E).

**Proof or retained obligation:** Every nonresonant tail cap decreases with T_c⊆T_b; resonant bits do not depend on b.

**Dependencies:** GBC-R007-0018, GBC-R007-0009

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0021 — Monotonicity under owner-stage enlargement

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For J⊆J′⊆Q_E, B_{b,J′}(E)≥B_{b,J}(E).

**Proof or retained obligation:** For one added r: source-stage size drops by |S_J∩H_r|, while its old tail cap was at least that loss; surviving tail caps only decrease when D_J grows. Iterate.

**Dependencies:** GBC-R007-0018, GBC-R007-0016, GBC-R007-0017

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0022 — Full-owner stage exactness and no-oracle cutoff

**Kind:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** At J=Q_E, B_{b,Q_E}(E)=|G(E)| for any b. At b≥floor(sqrt(M)), tail caps are exact source hits but sum may still overcount overlaps if J≠Q_E.

**Proof or retained obligation:** No tail remains for J=Q. For full b, T_b=P_M, so every cap counts actual source rows; a union bound can still repeat shared owners.

**Dependencies:** GBC-R007-0018, GBC-R007-0010

**Sources:** R007-SECONDARY-AUDIT

### GBC-R007-0023 — Strict positivity gives a physical prime-pair witness

**Kind:** UNIVERSAL_CONDITIONAL | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Statement:** For any E=2M≥6, b,J, B_{b,J}(E)≥1 ⇒ ∃ primes p≤M and E−p≥M such that p+(E−p)=E.

**Proof or retained obligation:** Since integer bound≤|G(E)|, positive implies nonempty source survivor set; R004 gives even-target countercase exclusion.

**Dependencies:** GBC-R007-0018, GBC-FIN-0021

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0024 — Independent finite audit of Prefix hybrid

**Kind:** FINITE_VERIFIED | **Evidence:** FINITE_PYTHON_ORACLES_PASSED

**Statement:** Primary set audit checked 804 even targets, 19074 cutoff/stage certificates and 84306 individual tail-owner upper comparisons; independent trial division checked 135 targets and 3198 configurations. All passed.

**Proof or retained obligation:** Numerical audits compare literal source primality and clipped upper divisibility; finite certificates only.

**Dependencies:** GBC-R007-0018, GBC-R007-0020, GBC-R007-0021

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0025 — C13 owner-pair lower-composite credits cannot be a direct source-prime gain

**Kind:** FORMALIZATION_GATE | **Evidence:** OPEN_CARRIER_CROSSWALK

**Statement:** C13 semiprime/semiprime credit examples at E=302 have lower L=49 and 133 (both composite); they are outside R007 P_M. Any direct claim that adding these J credits raises B_{b,J} is invalid without reintroducing the full composite-lower ledger.

**Proof or retained obligation:** C13 source-prepared native rows 49,133; check composite factors and J support. This is a strict carrier type warning, not a refutation of native J.

**Dependencies:** GBC-R007-0002, GBC-R007-0005, GBC-R007-0018

**Sources:** V71-C13-HANDOFF, KR-F3

### GBC-R007-0026 — V71 acceptance status and host gate

**Kind:** FORMALIZATION_GATE | **Evidence:** C13_PENDING_HOST_R007_UNCOMPILED

**Statement:** V71 C12 is host accepted isolated with 214 core/5 consumers; C13 ProofFix1 source is prepared but no accepted host receipt was found in R007 review. R007 native adapter has not been compiled.

**Proof or retained obligation:** Receipt separation between static KernelReview, host staged and installed V70; no automatic source acceptance.

**Dependencies:** GBC-R006-0025, GBC-R007-0024

**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-R007

### GBC-R007-0027 — G3 physical signed telescope shares endpoint, not intermediary capacities

**Kind:** UNIVERSAL_CONDITIONAL | **Evidence:** OPEN_TYPED_INTERMEDIATE_BRIDGE

**Statement:** KR-G3 identifies native unshifted physical survivors with goldbachSet cardinality; R007 source first-stage bound applies to the same final witness set after R004, but native Raw/Q*/K/J intermediate counts need separate typed embeddings.

**Proof or retained obligation:** Final cardinal target can be shared without termwise equality of full versus prime-source carriers.

**Dependencies:** GBC-R006-0029, GBC-R007-0018, GBC-R007-0005

**Sources:** KR-G3, V71-C13-HANDOFF

### GBC-R007-0028 — All-even margin remains an independent open theorem

**Kind:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_NONCIRCULAR_ALL_TARGET_MARGIN

**Statement:** Neither the nested Prefix upper masks nor the exact finite owner-stage bound establish ∀M≥3 ∃b,J with B_{b,J}(2M)>0 at a non-circular, uniformly controlled cutoff/stage. Final full-stage B=G is an identity, not a new proof.

**Proof or retained obligation:** Need explicit independent lower bound for retained prime sources versus physical capacities, preferably with b and owner-stage constrained independently of the unknown Goldbach witness population.

**Dependencies:** GBC-R007-0023, GBC-R007-0027, GBC-R006-0023

**Sources:** KR-G3, V71-C13-HANDOFF

### GBC-R007-0029 — R008 full-carrier signed owner-credit transfer required

**Kind:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_FULL_CARRIER_NATIVE_MAP

**Statement:** R008 must prove an aligned finite-set decomposition relating P_M and C_M to native C12 Raw/Qstar/K, C13 composite/composite J, endpoint self-prime rescue and square/mixed species, then establish an independently strict envelope.

**Proof or retained obligation:** Prove coordinate map and inverse with identical M,z and physical clipping, and owner disjointness before any cardinal addition. Do not mix C13 credit and R007 P-M.

**Dependencies:** GBC-R007-0005, GBC-R007-0025, GBC-R007-0028

**Sources:** V71-C13-HANDOFF, V71-C12-GAPS

## KernelReview and V71 replay status

S02-08G3 source inspection: 265/541 legacy paths, 108/145 Track A; not a fresh compilation. V71 C12 ProofFix1 isolated staged host accepted (214 core/five consumer axiom reports on permitted foundations), installed V70 unchanged. C13 ProofFix1 source prepared, host acceptance not observed at latest checked LedgerLog. R007 adapter uncompiled.

## R008 acceptance gate

Prove same-M, same-z typed coordinates and injections from all-odd physical source to native C12 Raw/Qstar/K and C13 composite/composite J, with first-owner/overlap credit and self-prime exceptions. Then seek an independent uniform positivity inequality in a non-circular carrier. Keep former registry objects unchanged.

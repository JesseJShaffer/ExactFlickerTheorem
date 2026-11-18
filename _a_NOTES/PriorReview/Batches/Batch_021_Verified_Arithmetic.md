# Batch 021 — Verified Arithmetic and Theorem Records

**Manifest assignment:** 12 files, 158,308 bytes; source dates 2026-10-03–2026-10-04.  **Review date:** 2026-10-13.

**Method.** Each numbered entry states the source-supported result, full applicable domain, and the arithmetic derivation or precisely bounded source-reported validation. Categories are **EXACT ARITHMETIC**, **FINITE AUDIT (SOURCE REPORTED)**, **INDEPENDENT FINITE CHECK**, **ARCHITECTURE REGISTRY**, and **BENCHMARK RECEIPT**. Proposed Lean formalizations are identified as such. Source documents for this batch report scripts, mathematical derivations, and theorem candidates; the present review uses those reported evidence types.

## Source register

| ID | Date | Assigned LedgerLog source | Manifest bytes |
|---|---|---|---:|
| S01 | 2026-10-03 | [5UP_Wave_Segment_Flicker_Milestones_2_3_Checkpoint_2026-10-03.md](https://drive.google.com/file/d/1i6LNwo8ruN2OQvO6TPD1GPBvqDott08q/view) | 9,036 |
| S02 | 2026-10-03 | [WAVE_FLICKER_RAW_V1_README.md](https://drive.google.com/file/d/1EvC-sSlEsgTFc_061yzj9wDwQeksVMO9/view) | 3,178 |
| S03 | 2026-10-03 | [5UP_Procession_Registry_Checkpoint_2026-10-03.json](https://drive.google.com/file/d/1ZiftzwA954mUg_0w4lXxAToIsKtnsAYs/view) | 12,928 |
| S04 | 2026-10-03 | [5UP_Procession_Registry_Checkpoint_2026-10-03.md](https://drive.google.com/file/d/1hfnoBUw-LM-K8fggUwSNP3H3f1OGZoow/view) | 23,359 |
| S05 | 2026-10-03 | [5UP_Modular_Wave_Shears_Rays_Flicker_Reference_2026-10-03.md](https://drive.google.com/file/d/1--8sLyafpixGIaM108HjphOVOer_Xk8r/view) | 23,124 |
| S06 | 2026-10-03 | [5UP_Wave_Segment_Flicker_Milestones_2_3_4_IdeaFile_2026-10-03.json](https://drive.google.com/file/d/1rgkjysHNM7I8fFDIIQwMR0-0-5PNHlS4/view) | 13,427 |
| S07 | 2026-10-03 | [5UP_Wave_Segment_Flicker_Milestones_2_3_4_Checkpoint_2026-10-03.md](https://drive.google.com/file/d/1Mz9r-jNeikyhA_6rpEjvJtpc0ldSJEHO/view) | 20,106 |
| S08 | 2026-10-03 | [5UP_Wave_Segment_Flicker_N10_N11_IdeaFile_2026-10-03.json](https://drive.google.com/file/d/1cpt6z3_oMnvCB0R60eh5VnSZ9lC9RPAN/view) | 8,741 |
| S09 | 2026-10-03 | [5UP_Wave_Segment_Flicker_N10_N11_Control_Checkpoint_2026-10-03.md](https://drive.google.com/file/d/1eMz6uJIIKRwOzro3CQS4_SMQeV1TU2H5/view) | 19,102 |
| S10 | 2026-10-04 | [5UP_Step17_18_Cube_Lighthouse_Bonferroni_Checkpoint_2026-10-04.md](https://drive.google.com/file/d/1LiiRZhRtcUfHeokIcpPDLrMwHEtkokyh/view) | 12,421 |
| S11 | 2026-10-04 | [5UP_Step6X_to_Step16_Research_Checkpoint_2026-10-04.md](https://drive.google.com/file/d/1dThQz-sjWN-LwHGY0x51LTRAnYUNKgXZ/view) | 10,963 |
| S12 | 2026-10-04 | [RUN_MUR_STEP6X_TO_STEP14_ORCHESTRATOR_2026-10-04.md](https://drive.google.com/file/d/1J0jk-L-UGuDf7XJ8B_PRUKBptZ5w-y8h/view) | 1,923 |

**Population convention.** In the Flicker/OMC records, \(A=N!\), \(W=N\#\), \(\Gamma=A/W\), \(Q_A=\Gammaarphi(W)\), and \(j\) indexes one-sided factorial WaveSets. In the paired MUR/cube records, \(E=2M\), \(L=M-R\), \(U=M+R\), and the physical radius domain and small-prime endpoint exceptions follow the cited source. Distinct raw strikes, their union, LPF owner classes, and paired Goldbach survivors are different populations.

## Numbered evidence record

### A. Exact factorial-wave, phase, and one-sided owner arithmetic

#### PR-021-001 — Factorial–primorial bridge

**Result.** For integer N≥2, N! = (N#) Γ_N and Γ_N = ∏_{2≤c≤N, c composite} c.

**Domain / hypotheses.** N≥2; N# is the product of primes ≤N.

**Derivation or evidence.** Separate the factors 2,…,N into their prime and composite members.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S05,S08,S09.

#### PR-021-002 — Composite-multiplier prime-step recurrence

**Result.** If N is prime, Γ_N=Γ_{N−1}.

**Domain / hypotheses.** N≥3 prime.

**Derivation or evidence.** N divides both N! and N#, introducing one copy on each side.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S08,S09.

#### PR-021-003 — Composite-multiplier composite-step recurrence

**Result.** If N is composite, Γ_N=NΓ_{N−1}.

**Domain / hypotheses.** N≥4 composite.

**Derivation or evidence.** N enters the factorial and leaves primorial prime support unchanged.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S08,S09.

#### PR-021-004 — Fixed base-phase congruence

**Result.** jA+r ≡ r (mod p) for each p|W.

**Domain / hypotheses.** A=N!, W=N#, j≥1, r integer, p prime ≤N.

**Derivation or evidence.** W|A ensures p|jA.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S05,S07,S09.

#### PR-021-005 — Unique reduced-channel lift

**Result.** Every r∈[0,A) with gcd(r,W)=1 is uniquely r=a+tW with 0≤a<W, gcd(a,W)=1, 0≤t<Γ.

**Domain / hypotheses.** A=ΓW positive integers.

**Derivation or evidence.** Euclidean division of r by W.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S05,S07.

#### PR-021-006 — Allowed coordinates in one WaveSet

**Result.** Q_A = Γ φ(W) = Aφ(W)/W.

**Domain / hypotheses.** All r∈[0,A), gcd(r,W)=1; A=ΓW.

**Derivation or evidence.** There are Γ complete W-periods, each with φ(W) reduced residues.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S07,S09.

#### PR-021-007 — Higher-prime compact channel equation

**Result.** q|(jA+a+tW) iff t ≡ −jΓ−aW⁻¹ (mod q).

**Domain / hypotheses.** q>N prime; a reduced residue modulo W; 0≤t<Γ.

**Derivation or evidence.** Cancel invertible W modulo q after substituting A=ΓW.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S05,S06,S07.

#### PR-021-008 — Phase transfer rule

**Result.** (j+h) mod q = ((j mod q)+h) mod q.

**Domain / hypotheses.** Integer j,h; q≥2.

**Derivation or evidence.** Associativity of integer residues.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S06,S07.

#### PR-021-009 — Compact per-prime reconstruction state

**Result.** For q>N, (q,j mod q,Γ mod q) together with reduced-residue channels and W suffices to regenerate the entire raw q-strike set.

**Domain / hypotheses.** Fixed N, A=ΓW, fixed q, relative coordinates 0≤r<A.

**Derivation or evidence.** The channel congruence gives precisely the t residues within each finite lift range.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S05,S07.

#### PR-021-010 — Raw q-strike family

**Result.** H_q(j) = #{r∈[0,A): gcd(r,W)=1 and q|jA+r}.

**Domain / hypotheses.** q>N prime, j≥1.

**Derivation or evidence.** Definition of higher-prime raw incidence on the fixed PrefixFilter.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S08,S09.

#### PR-021-011 — Coprime-count inclusion–exclusion

**Result.** C_W(x)=Σ_{d|W} μ(d)⌊x/d⌋ counts integers 1≤t≤x with gcd(t,W)=1.

**Domain / hypotheses.** W squarefree, x≥0.

**Derivation or evidence.** Ordinary inclusion–exclusion on prime divisors of W.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S09.

#### PR-021-012 — Raw strike exact interval formula

**Result.** H_q(j)=C_W(⌊((j+1)A−1)/q⌋)−C_W(⌊(jA−1)/q⌋).

**Domain / hypotheses.** q>N prime, integer j≥1, W|A.

**Derivation or evidence.** Write each multiple as qt; gcd(qt,W)=1 iff gcd(t,W)=1.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S08,S09.

#### PR-021-013 — Raw q-period in WaveSet index

**Result.** H_q(j+q)=H_q(j).

**Domain / hypotheses.** q>N prime, j≥1.

**Derivation or evidence.** Translation of the physical interval by qA preserves q-divisibility and fixed W-phase.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S08,S09.

#### PR-021-014 — Complete raw clock conservation

**Result.** Σ_{s=0}^{q−1} H_q(j+s)=Q_A.

**Domain / hypotheses.** q>N prime, j≥1.

**Derivation or evidence.** Every allowed relative channel is hit exactly once among q consecutive WaveSet indices, since gcd(q,A)=1.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S08,S09.

#### PR-021-015 — Raw coordinate return

**Result.** If q|h, then ℋ_q(j+h)=ℋ_q(j).

**Domain / hypotheses.** q>N prime, h integer, ℋ_q(j) as defined above.

**Derivation or evidence.** q|hA makes corresponding divisibility predicates identical for each r.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S08,S09.

#### PR-021-016 — Raw coordinate disjointness

**Result.** If q∤h, then ℋ_q(j+h)∩ℋ_q(j)=∅.

**Domain / hypotheses.** q>N prime, h integer.

**Derivation or evidence.** A common coordinate yields q|hA; coprimality of q and A forces q|h.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S08,S09.

#### PR-021-017 — Qualified raw intersection biconditional

**Result.** If ℋ_q(j) is populated, then ℋ_q(j+h)∩ℋ_q(j) is populated exactly when q|h.

**Domain / hypotheses.** q>N prime, ℋ_q(j) nonempty.

**Derivation or evidence.** Combine exact return with exact disjointness.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S08,S09.

#### PR-021-018 — Complete-horizon composite union

**Result.** The distinct union of raw higher-prime strike coordinate sets equals the set of composite PrefixFilter-allowed integers.

**Domain / hypotheses.** Physical one-sided WaveSet j≥1; q enumerated for all N<q≤√((j+1)A−1).

**Derivation or evidence.** Every composite has a prime factor at most its square root; PrefixFilter excludes lower factors.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S02,S07,S08,S09.

#### PR-021-019 — Unique first-owner partition

**Result.** D_j=Σ_q D_q(j) equals the distinct composite conditional population.

**Domain / hypotheses.** Complete square-root detection horizon, q>N; every composite assigned its least prime factor.

**Derivation or evidence.** Uniqueness of least prime divisor partitions the union of raw hit sets.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S06,S07,S08,S09.

#### PR-021-020 — First-owner square activation

**Result.** A prime q first LPF-owns a composite at q².

**Domain / hypotheses.** q prime; composite n with lpf(n)=q.

**Derivation or evidence.** n=qt with t≥q, so n≥q²; equality at q².

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-021 — First-owner horizon

**Result.** Every active first owner in [jA,(j+1)A) satisfies q²<(j+1)A.

**Domain / hypotheses.** j≥1, q=lpf(composite n) within half-open WaveSet.

**Derivation or evidence.** q²≤n<(j+1)A.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-022 — Owner activation-frontier interval

**Result.** New prime-square activations belong to √(jA)≤q<√((j+1)A).

**Domain / hypotheses.** jA≤q²<(j+1)A, real square roots, prime q.

**Derivation or evidence.** Take square roots of the activation inequalities.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-023 — Frontier width identity

**Result.** √((j+1)A)−√(jA)=√A/(√(j+1)+√j).

**Domain / hypotheses.** A>0, j≥1.

**Derivation or evidence.** Rationalize the difference of square roots.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-024 — Inherited-owner horizon

**Result.** For j+1<A, every active LPF owner in WaveSet j is less than A.

**Domain / hypotheses.** A>0, j≥1, j+1<A.

**Derivation or evidence.** q<√((j+1)A)<A.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-025 — One-sided candidate translation bijection

**Result.** jA+r maps to (j+h)A+r, preserving gcd(r,W)=1.

**Domain / hypotheses.** Fixed N, h integer for valid WaveSet indices.

**Derivation or evidence.** W|A and the relative coordinate r is unchanged.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S06,S07.

#### PR-021-026 — One-sided candidate cardinal invariance

**Result.** |𝒜_j|=Q_A for every j, with Δ_hA_j=0.

**Domain / hypotheses.** One-sided factorial-relative candidate set 𝒜_j={r∈[0,A):gcd(r,W)=1}.

**Derivation or evidence.** Canonical relative coordinate identification preserves membership and cardinal.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S06,S07.

#### PR-021-027 — One-sided candidate bitmap turnover

**Result.** Canonical relative-coordinate candidate loss, gain, and symmetric-difference turnover are each zero.

**Domain / hypotheses.** One-sided factorial-relative candidate sets at any two valid wave indices.

**Derivation or evidence.** The two candidate sets coincide exactly.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S01,S06,S07.

#### PR-021-028 — One-sided survivor mass identity

**Result.** M_j=Q_A−D_j.

**Domain / hypotheses.** Complete-horizon one-sided LPF obstruction ledger.

**Derivation or evidence.** The fixed candidate set partitions into unique composite owners and prime survivors.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S06,S07,S09.

#### PR-021-029 — One-sided obstruction transfer

**Result.** T_{j,h}=D_{j+h}−D_j.

**Domain / hypotheses.** One-sided candidate geometry, fixed factorial anchor.

**Derivation or evidence.** Definition of signed change in exact unique-owner obstruction count.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-030 — One-sided survivor transfer

**Result.** M_{j+h}=M_j−T_{j,h}.

**Domain / hypotheses.** Complete one-sided LPF ledger at both segments and |𝒜|=Q_A.

**Derivation or evidence.** Subtract the two equal candidate-count partition identities.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S06,S07.

#### PR-021-031 — Conditional one-sided margin persistence

**Result.** T_{j,h}<M_j iff M_{j+h}>0.

**Domain / hypotheses.** One-sided fixed-candidate-wave setting and exact finite counts.

**Derivation or evidence.** Substitute M_{j+h}=M_j−T_{j,h} into the inequality.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S06,S07.

#### PR-021-032 — Same-owner return necessary condition

**Result.** If a relative coordinate has the same higher LPF owner q in WaveSets j and j+h, then q|h.

**Domain / hypotheses.** q>N prime, both corresponding absolute integers composite and LPF-owned by q.

**Derivation or evidence.** Subtract two q-divisibility equations and cancel A modulo q.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S06,S07.

#### PR-021-033 — First-owner-free displacement

**Result.** If h has no prime divisor greater than N, then no relative coordinate retains the same higher LPF owner.

**Domain / hypotheses.** Two valid WaveSet indices, all higher owners q>N.

**Derivation or evidence.** Apply the same-owner necessary condition.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S06,S07.

#### PR-021-034 — Prime-support absorption at N=11

**Result.** W_10=210, W_11=2310, Γ_10=Γ_11=17280.

**Domain / hypotheses.** N=10→11 factorial/primorial transition.

**Derivation or evidence.** 11 is prime; Γ stays fixed and W receives factor 11.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S08,S09.

#### PR-021-035 — Factorial/primorial control N=5

**Result.** N=5: A=120, W=30, Γ=4, φ(W)=8, Q_A=32.

**Domain / hypotheses.** Explicit arithmetic at N=5.

**Derivation or evidence.** Independent product, totient residue count, and factorial/primorial factorization agree with cited controls.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S01,S07,S09.

#### PR-021-036 — Factorial/primorial control N=7

**Result.** N=7: A=5,040, W=210, Γ=24, φ(W)=48, Q_A=1,152.

**Domain / hypotheses.** Explicit arithmetic at N=7.

**Derivation or evidence.** Independent product, totient residue count, and factorial/primorial factorization agree with cited controls.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S01,S07,S09.

#### PR-021-037 — Factorial/primorial control N=10

**Result.** N=10: A=3,628,800, W=210, Γ=17,280, φ(W)=48, Q_A=829,440.

**Domain / hypotheses.** Explicit arithmetic at N=10.

**Derivation or evidence.** Independent product, totient residue count, and factorial/primorial factorization agree with cited controls.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S01,S07,S09.

#### PR-021-038 — Factorial/primorial control N=11

**Result.** N=11: A=39,916,800, W=2,310, Γ=17,280, φ(W)=480, Q_A=8,294,400.

**Domain / hypotheses.** Explicit arithmetic at N=11.

**Derivation or evidence.** Independent product, totient residue count, and factorial/primorial factorization agree with cited controls.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S01,S07,S09.

#### PR-021-039 — Raw-clock independent bounded sample

**Result.** For N=5 and N=7, every q prime with N<q<40 satisfied full-cycle conservation, q-period return, and tested coordinate disjointness.

**Domain / hypotheses.** N∈{5,7}, j mod q throughout one full q-cycle; h=1,…,min(q,7).

**Derivation or evidence.** Direct Python set enumeration of physical relative coordinates agrees with modular identities.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S02,S08,S09.

### B. Procession registry and typed architecture

#### PR-021-040 — Registry definition — Unit Procession

**Result.** (N,lpf(N),N/lpf(N))

**Domain / hypotheses.** N≥2; lpf defined.

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: direct least-prime-factor decomposition.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-041 — Registry definition — Procession of Squares

**Result.** (N,d,N/d) with d=max{v:v|N and v≤√N}

**Domain / hypotheses.** N≥1; factor-pair boundary

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: finite divisor maximum.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-042 — Registry definition — Inverse Procession

**Result.** (N,N/lpf(N),lpf(N))

**Domain / hypotheses.** N≥2; lpf defined

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: coordinate swap of Unit state.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-043 — Registry definition — Modular Procession

**Result.** (N,⌊N/F⌋,N mod F)

**Domain / hypotheses.** N≥0, F≥1

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: Euclidean division.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-044 — Registry definition — Totient/Coprime Procession

**Result.** (N,φ(N),N/φ(N))

**Domain / hypotheses.** N≥1

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: totient and reciprocal coprime-density coordinate.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-045 — Registry definition — Proximity/Prime-Gap Procession

**Result.** (N,N−P_prev,P_next−N)

**Domain / hypotheses.** N having defined bounding primes

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: two neighboring strict prime distances.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-046 — Registry definition — Omega/Weight Procession

**Result.** (N,Ω(N),ω(N))

**Domain / hypotheses.** N≥2

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: prime factors counted with multiplicity versus distinct.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-047 — Registry definition — Partition/Goldbach Procession

**Result.** (E,R,K_min) with mirror anchors (1/2−R)E and (1/2+R)E

**Domain / hypotheses.** fixed even E, declared fracture index R and existing valid-pair minimization domain

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: later fracture-indexed registry formulation.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-048 — Registry definition — Scale-Invariant/Exponential Procession

**Result.** (N,⌊log₂N⌋,N−2^⌊log₂N⌋)

**Domain / hypotheses.** N≥1

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: dyadic Euclidean shell and offset.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-049 — Registry definition — Square-Root/Large-Prime-Factor Boundary Procession

**Result.** (E,Y,E−Y) where Y is smallest prime divisor >√E

**Domain / hypotheses.** even E with such a prime divisor

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: factor-boundary additive complement selection.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-050 — Registry definition — Least-Odd-Factor Procession

**Result.** (E,W,E−W) where W is least odd prime divisor

**Domain / hypotheses.** even E with odd prime divisor

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: smallest nontrivial odd-factor selection.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-051 — Registry definition — Midpoint-Prime Procession

**Result.** (E,S,E−S) with S least prime >E/2

**Domain / hypotheses.** even E and declared complement-coordinate domain

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: first prime above midpoint choice.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-052 — Registry definition — Complementary Procession

**Result.** (E,p,E−p) over prime layers 3≤p≤E/2

**Domain / hypotheses.** even E and candidate prime p

**Derivation or evidence.** The October 3 architecture registry declares this indexed arithmetic-state map: layered additive complement indexing.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-053 — Registry cardinality

**Result.** The October 3 canonical working registry lists 13 distinct named procession families.

**Domain / hypotheses.** Dated registry version 2026-10-03.

**Derivation or evidence.** Count the 13 explicitly indexed entries in both MD and JSON registers.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-054 — 5UP generic state-map definition

**Result.** A procession is modeled as a typed indexed state map P_α:I_α→S_α.

**Domain / hypotheses.** 5UP October 3 architecture recommendation.

**Derivation or evidence.** Each registered procession has its own index space and state type.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-055 — Full and prime modular signature relation

**Result.** Prime Modular Signature is the restriction of Full Modular Signature to prime modulus indices.

**Domain / hypotheses.** A fixed integer and compatible modulus index ranges.

**Derivation or evidence.** Both use the same quotient/remainder map; only the index family changes.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S04,S05.

#### PR-021-056 — Unit/Inverse information equivalence

**Result.** The Unit and Inverse Processions contain the same LPF/cofactor pair in reversed coordinate order.

**Domain / hypotheses.** N≥2.

**Derivation or evidence.** Coordinate transposition is an involution.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-057 — Square Procession diagonal

**Result.** In the Procession of Squares, Y=Z iff N is a perfect square.

**Domain / hypotheses.** N≥1; Y maximal divisor not above √N, Z=N/Y.

**Derivation or evidence.** Equality gives N=Y²; a square has d=√N in the allowed factor set.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-058 — Proximity gap-width identity

**Result.** (N−P_prev)+(P_next−N)=P_next−P_prev.

**Domain / hypotheses.** Both surrounding strict primes exist.

**Derivation or evidence.** Cancel N.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-059 — Omega repetition test

**Result.** Ω(N)=ω(N) iff N is squarefree.

**Domain / hypotheses.** N≥2.

**Derivation or evidence.** Distinct primes count once; repeated multiplicity adds positive excess.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-060 — Dyadic exact shell

**Result.** For b=⌊log₂N⌋, N=2^b+(N−2^b) with 0≤N−2^b<2^b.

**Domain / hypotheses.** N≥1.

**Derivation or evidence.** Definition of integer bit-length dyadic band.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-061 — Midpoint-Prime success criterion

**Result.** If both S and E−S are prime, then E=S+(E−S) is a prime-complement decomposition.

**Domain / hypotheses.** Even E, S first prime greater than E/2, E−S≥2.

**Derivation or evidence.** Additive complement identity.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-062 — Complementary layer Goldbach condition

**Result.** A Complementary Procession layer (E,p,E−p) realizes a Goldbach pair exactly when its complement E−p is also prime.

**Domain / hypotheses.** Even E, p prime, 3≤p≤E/2.

**Derivation or evidence.** One endpoint is prime by the layered index; the other is tested as the complement.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S03,S04.

#### PR-021-063 — Architecture role of MUR

**Result.** MUR is recorded as a mass-summing/comparative method over aligned procession states.

**Domain / hypotheses.** October 3 registry terminology.

**Derivation or evidence.** Registry separates typed procession maps from state comparison methods.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-064 — Architecture role of OMC

**Result.** OMC is recorded as the Omega-Modular-Complement structure with complement, obstruction, owner, and saturation data.

**Domain / hypotheses.** October 3 registry terminology.

**Derivation or evidence.** Definition explicitly composes several arithmetic state/owner layers.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-065 — Architecture role of 5iBER

**Result.** 5iBER expands as 5UP Indexed Bundle of Embedded Relations, relating typed arithmetic states.

**Domain / hypotheses.** October 3 registry.

**Derivation or evidence.** Name/role are explicitly recorded in both registry formats.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

#### PR-021-066 — Architecture role of 19UP

**Result.** 19UP is recorded as a historical experimental 5UP configuration name rather than a fixed dimension count.

**Domain / hypotheses.** October 3 registry.

**Derivation or evidence.** The 19UP historical state fields mix scalars, paired, optional and fracture-indexed states.

**Evidence class:** ARCHITECTURE REGISTRY. **Sources:** S03,S04.

### C. Modular Wave, Shears, Rays, and Lighthouse geometry

#### PR-021-067 — Euclidean modular state

**Result.** X=mQ_m(X)+r_m(X), Q_m(X)=⌊X/m⌋ and 0≤r_m(X)<m.

**Domain / hypotheses.** X≥0, integer modulus m≥1.

**Derivation or evidence.** Division algorithm.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-068 — Factorial Lighthouse zero phase

**Result.** For A=N!, every modulus 2≤m≤N has A mod m=0.

**Domain / hypotheses.** N≥2.

**Derivation or evidence.** Every integer m≤N appears as a factor of N!.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-069 — Full-modulus least common reset

**Result.** lcm(2,3,…,N) is the smallest positive integer divisible by all moduli 2,…,N.

**Domain / hypotheses.** N≥2.

**Derivation or evidence.** Definition of least common multiple; N! is another common multiple.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-070 — Primorial prime-zero spine

**Result.** For W=N#, every prime p≤N has W mod p=0.

**Domain / hypotheses.** N≥2.

**Derivation or evidence.** W contains each such p once.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-071 — Zero-phase proper versus terminal divisor

**Result.** For prime q and X≥q, q|X is terminal when X=q; a proper prime-divisor obstruction has q<X.

**Domain / hypotheses.** Prime q, positive X.

**Derivation or evidence.** Divisibility predicate together with strict endpoint inequality.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-072 — Fixed-quotient diagonal shear

**Result.** Under (X,m)→(X+1,m+1) preserving quotient Q, the residual changes by r′=r−(Q−1).

**Domain / hypotheses.** X=Qm+r, valid same-Q next modular cell.

**Derivation or evidence.** Expand X+1=Q(m+1)+(r−Q+1).

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-073 — Diagonal shear within Q=1

**Result.** For fixed quotient Q=1, the residual slope per diagonal lattice step is 0.

**Domain / hypotheses.** The step remains within quotient band Q=1.

**Derivation or evidence.** Apply r′−r=1−Q.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-074 — Diagonal shear within Q=2

**Result.** For fixed quotient Q=2, the residual slope per diagonal lattice step is -1.

**Domain / hypotheses.** The step remains within quotient band Q=2.

**Derivation or evidence.** Apply r′−r=1−Q.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-075 — Diagonal shear within Q=3

**Result.** For fixed quotient Q=3, the residual slope per diagonal lattice step is -2.

**Domain / hypotheses.** The step remains within quotient band Q=3.

**Derivation or evidence.** Apply r′−r=1−Q.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-076 — MUR dual radius classes

**Result.** q divides M−R iff R≡M (mod q); q divides M+R iff R≡−M (mod q).

**Domain / hypotheses.** Positive modulus prime q, E=2M, integer radius R.

**Derivation or evidence.** Rearrange each endpoint congruence.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-077 — Odd-prime synchronized radius class

**Result.** For odd q dividing E, the two forbidden radius classes coincide modulo q.

**Domain / hypotheses.** q odd prime, q|E=2M.

**Derivation or evidence.** Invert 2 modulo q to deduce q|M.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-078 — Odd-prime split radius classes

**Result.** For odd q with q∤E, the two forbidden radius classes are distinct.

**Domain / hypotheses.** q odd prime, q∤2M.

**Derivation or evidence.** If M≡−M mod q then q|2M, contrary to the assumption.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-079 — CRT-safe ray phase preservation

**Result.** X_k=kP+a obeys X_k≡a (mod m) for each m|P.

**Domain / hypotheses.** Integer k≥0, m positive divisor of P.

**Derivation or evidence.** m|kP.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-080 — Factorial WaveSet division

**Result.** WaveSet_j(A)=[jA,(j+1)A) with each integer X uniquely X=jA+r for 0≤r<A.

**Domain / hypotheses.** A>0, j≥1, half-open interval.

**Derivation or evidence.** Euclidean offset from the segment start.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-081 — Structural paired bitmap

**Result.** B_W(M−R)∧B_W(M+R) equals 1 exactly when both endpoint gcd values with W equal 1.

**Domain / hypotheses.** E=2M, R with positive endpoints, B_W(x)=1 iff gcd(x,W)=1.

**Derivation or evidence.** Boolean conjunction of two coprimality predicates.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-082 — Realized prime pair bitmap

**Result.** Z_1(M−R)∧Z_1(M+R) equals 1 exactly when both endpoints are prime.

**Domain / hypotheses.** Positive endpoints >1; Z_1(n) is Unit cofactor-1 prime indicator.

**Derivation or evidence.** The Unit cofactor equals one iff n=lpf(n), i.e. n prime.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-083 — Raw versus owner clock distinction

**Result.** The raw return condition q|h controls returning divisibility phase; the LPF owner return also requires preservation against smaller owners.

**Domain / hypotheses.** q>N, compared WaveSets and fixed physical coordinate r.

**Derivation or evidence.** LPF owner requires absence of every smaller divisor.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05,S07.

#### PR-021-084 — Flicker drift accounting

**Result.** Δf_j=(P_j−P_{j+1})/Q_A=(L_j−R_j)/Q_A.

**Domain / hypotheses.** One-sided equal candidate count, L_j losses and R_j recoveries of realized prime coordinates.

**Derivation or evidence.** Partition symmetric difference into loss/gain.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

#### PR-021-085 — Flicker bitmap turnover

**Result.** χ_j=(L_j+R_j)/Q_A.

**Domain / hypotheses.** Same fixed relative-coordinate universe at two consecutive WaveSets.

**Derivation or evidence.** Cardinality of the symmetric difference equals losses plus gains.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S05.

### D. Dated Flicker Milestone-2–4 and N10/N11 finite measurements

#### PR-021-086 — Milestone-2 N=10 exact benchmark

**Result.** N=10 raw phase/progression comparison reported zero coordinate mismatches across six listed segments and 934 higher primes.

**Domain / hypotheses.** A=3,628,800; W=210; j=1,2,5,10,12,14.

**Derivation or evidence.** Source-reported complete comparison of enumerated prime-set coordinates.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S01.

#### PR-021-087 — Milestone-2 N=10 measured runtimes

**Result.** Progression 3.009994 s; direct phase 0.758367 s; transfer phase 0.743266 s, in the reported ordered benchmark.

**Domain / hypotheses.** Python implementation and N=10 six-segment run.

**Derivation or evidence.** Reported wall timings give approximately 3.969× and 4.050× ratios.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S01.

#### PR-021-088 — Milestone-2 N=10 modeled work accounting

**Result.** Progression modeled work 55,438,480 and phase modeled work 6,604,896; ratio 0.11913919717856622.

**Domain / hypotheses.** Same finite script benchmark; non-equivalent modeled operations.

**Derivation or evidence.** Reported work ledger: 27,719,240 visits + gcd tests versus channel solves + emitted hits.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S01.

#### PR-021-089 — Milestone-2 N=10 compact state

**Result.** Reported compact base state 29,888 bytes, six dense aggregate masks 21,772,800 bytes, hypothetical per-q byte masks 20,335,795,200 bytes.

**Domain / hypotheses.** N=10, six segments, 934 q; hypothetical mask sizes are logical allocations.

**Derivation or evidence.** Source-reported storage accounting.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S01.

#### PR-021-090 — Milestone-2 N=11 hardened provenance

**Result.** Prime inventory validated through 997 and a deterministic sieve supplied its tail; phase coordinate and count mismatches were zero.

**Domain / hypotheses.** N=11, segments 1,2,5,10,12,14,18,20,24,30,50,100; 6359 higher primes through q≤63494.

**Derivation or evidence.** Source-reported hardened reconstruction audit.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-091 — Milestone-2 N=11 measured runtimes

**Result.** Progression 166.401261 s, direct phase 47.986362 s, transfer phase 48.212152 s.

**Domain / hypotheses.** Single ordered Python pass at N=11.

**Derivation or evidence.** Ratios approximately 3.468× and 3.451× are measured benchmark receipts.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-092 — Milestone-2 N=11 modeled operation ratio

**Result.** Modeled progression work 1,339,254,026; phase work 175,771,088; ratio approximately 0.1312455.

**Domain / hypotheses.** N=11, all tested segments, reported accounting convention.

**Derivation or evidence.** Source-reported progression and phase modeled work quantities.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-093 — Milestone-2 N=11 compact state sizing

**Result.** Reported compact base state 203,488 bytes and 12-segment compact state 2,441,856 bytes.

**Domain / hypotheses.** N=11, 6359 higher primes; logical state bytes.

**Derivation or evidence.** Source-reported memory accounting.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-094 — Milestone-2 N=11 comparison bit and byte sizes

**Result.** Dense aggregate bit-packed 59,875,200 bytes and byte-mask 479,001,600 bytes; hypothetical per-q bit-packed 380,746,396,800 and per-q byte-mask 3,045,971,174,400 bytes.

**Domain / hypotheses.** N=11, 12 segments, 6359 q; last two are logical comparison representations.

**Derivation or evidence.** Source-reported representation-size accounting.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-095 — Milestone-3 reduced residue audit

**Result.** The N=11 audit reported A mod W=0, |{a<W:gcd(a,W)=1}|=480=φ(2310), zero proof-audit failures.

**Domain / hypotheses.** N=11, A=39916800, W=2310.

**Derivation or evidence.** Source-reported structure assertions.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-096 — Milestone-4 owner/factor validation

**Result.** 3,072 deterministic owner/factor samples with zero validation failures.

**Domain / hypotheses.** N=11, 12 sampled WaveSets, q ceiling 63494.

**Derivation or evidence.** Source-reported LPF owner assignments cross-checked against deterministic factor validation.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-097 — Milestone-4 resource receipt

**Result.** Wall time 17.757147 s, CPU time about 17.746934 s, peak RSS 738,439,168 bytes.

**Domain / hypotheses.** N=11 owner sweep over 12 sample segments.

**Derivation or evidence.** Source-reported system resource measurements.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-098 — Milestone-4 persisted owner state

**Result.** 398,131,200 bytes across 12 segments of owner states.

**Domain / hypotheses.** N=11, reported representation, 12 sampled WaveSets.

**Derivation or evidence.** Source-reported 33,177,600 bytes per segment ×12.

**Evidence class:** BENCHMARK RECEIPT. **Sources:** S06,S07.

#### PR-021-099 — Milestone-4 owner census segment 1

**Result.** j=1: D_j=6,063,099; one-sided survivors=2,231,301; inherited D=5,970,073; frontier D=93,026; frontier owner primes=289.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-100 — Milestone-4 owner census segment 2

**Result.** j=2: D_j=6,126,493; one-sided survivors=2,167,907; inherited D=6,076,054; frontier D=50,439; frontier owner primes=218.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-101 — Milestone-4 owner census segment 5

**Result.** j=5: D_j=6,215,871; one-sided survivors=2,078,529; inherited D=6,195,271; frontier D=20,600; frontier owner primes=145.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-102 — Milestone-4 owner census segment 10

**Result.** j=10: D_j=6,283,794; one-sided survivors=2,010,606; inherited D=6,273,745; frontier D=10,049; frontier owner primes=97.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-103 — Milestone-4 owner census segment 12

**Result.** j=12: D_j=6,301,982; one-sided survivors=1,992,418; inherited D=6,293,908; frontier D=8,074; frontier owner primes=90.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-104 — Milestone-4 owner census segment 14

**Result.** j=14: D_j=6,315,763; one-sided survivors=1,978,637; inherited D=6,308,972; frontier D=6,791; frontier owner primes=84.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-105 — Milestone-4 owner census segment 18

**Result.** j=18: D_j=6,340,165; one-sided survivors=1,954,235; inherited D=6,335,191; frontier D=4,974; frontier owner primes=68.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-106 — Milestone-4 owner census segment 20

**Result.** j=20: D_j=6,349,335; one-sided survivors=1,945,065; inherited D=6,344,151; frontier D=5,184; frontier owner primes=74.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-107 — Milestone-4 owner census segment 24

**Result.** j=24: D_j=6,365,803; one-sided survivors=1,928,597; inherited D=6,362,125; frontier D=3,678; frontier owner primes=62.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-108 — Milestone-4 owner census segment 30

**Result.** j=30: D_j=6,386,527; one-sided survivors=1,907,873; inherited D=6,383,658; frontier D=2,869; frontier owner primes=55.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-109 — Milestone-4 owner census segment 50

**Result.** j=50: D_j=6,430,658; one-sided survivors=1,863,742; inherited D=6,428,978; frontier D=1,680; frontier owner primes=39.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-110 — Milestone-4 owner census segment 100

**Result.** j=100: D_j=6,489,474; one-sided survivors=1,804,926; inherited D=6,488,523; frontier D=951; frontier owner primes=31.

**Domain / hypotheses.** N=11, W=2310, A=39916800; complete square-root horizon.

**Derivation or evidence.** Source-reported owner ledger with independently checked D+M=8,294,400 and inherited+frontier=D.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-111 — Milestone-4 long-wave obstruction transfer

**Result.** D_100−D_1=426,375 and M_1−M_100=426,375.

**Domain / hypotheses.** N=11, compared j=1 to j=100.

**Derivation or evidence.** Subtract reported exact finite owner and survivor counts.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-112 — Milestone-4 frontier census comparison

**Result.** Frontier owner mass declined from 93,026 across 289 owner primes at j=1 to 951 across 31 at j=100.

**Domain / hypotheses.** Finite N=11 segment comparison, complete horizon.

**Derivation or evidence.** Source-reported frontier table; finite observation.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-113 — Milestone-4 raw-overlap accounting j=1

**Result.** 48,038,901 raw progression hits versus 6,063,099 unique owners; overlap excess 41,975,802.

**Domain / hypotheses.** N=11 Milestone-4 owner engine j=1; raw progression bookkeeping of that implementation.

**Derivation or evidence.** Subtract unique first-owner count from raw hit events reported by this engine.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-114 — Milestone-4 raw-overlap accounting j=100

**Result.** 55,802,245 raw progression hits versus 6,489,474 unique owners; overlap excess 49,312,771.

**Domain / hypotheses.** N=11 Milestone-4 owner engine j=100.

**Derivation or evidence.** Subtract unique owner count from engine raw progression events.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-115 — Milestone-4 adjacent obstruction drift

**Result.** T_{1,1}=D_2−D_1=63,394, approximately 0.764% of Q_A.

**Domain / hypotheses.** N=11 j=1→2.

**Derivation or evidence.** Reported owner table and candidate capacity 8,294,400.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-116 — Milestone-4 adjacent coordinate turnover

**Result.** Xi_{1,1}=7,725,112, approximately 93.14% of Q_A.

**Domain / hypotheses.** N=11 owner-coordinate state j=1→2.

**Derivation or evidence.** Source-reported owner-state comparison.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-117 — Milestone-4 adjacent owner transition components

**Result.** Survivor→composite 1,662,013; composite→survivor 1,598,619; composite→composite changed owner 4,464,480.

**Domain / hypotheses.** N=11 owner states j=1→2.

**Derivation or evidence.** Components sum to Xi=7,725,112 and first two net to T=63,394.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-118 — Milestone-4 adjacent owner-spectrum distance

**Result.** Σ_q|D_q(2)−D_q(1)|=194,086, about 2.340% of Q_A.

**Domain / hypotheses.** N=11, j=1→2.

**Derivation or evidence.** Source-reported owner-spectrum L¹ census, distinct from 93.14% coordinate turnover.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-119 — Milestone-4 raw 13-clock return

**Result.** For N=11, q=13, h=13, the owner fiber at j=1 returns with 638,031 same-owner composites.

**Domain / hypotheses.** N=11, j=1→14, q=13 the smallest higher prime.

**Derivation or evidence.** Raw clock returns; no smaller higher owner can take q=13 coordinates.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S07,S09.

#### PR-021-120 — Milestone-4 offset 11 same-owner zero

**Result.** At N=11, the source-reported same-owner composite count for j=1→12 (h=11) is zero.

**Domain / hypotheses.** h=11 has no prime factor greater than N=11.

**Derivation or evidence.** Special case of exact same-owner divisibility theorem; source OMC table reports zero.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S06,S07.

#### PR-021-121 — Raw wave events and coverage N=10

**Result.** Across segments 1 and 100: raw events 1,139,736→1,139,843; distinct struck coordinates 595,163→645,224; collision excess 544,573→494,619.

**Domain / hypotheses.** Finite N=10 raw-strike audit, complete square-root detection horizon.

**Derivation or evidence.** Each reported collision excess equals raw events minus distinct coverage.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-122 — Raw wave transfer decomposition N=10

**Result.** Δraw events=+107; Δdistinct=+50,061; Δcollision excess=-49,954.

**Domain / hypotheses.** N=10, 1→100 finite WaveSet comparison.

**Derivation or evidence.** Subtract exact source-reported endpoints; Δevents=Δdistinct+Δcollision.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-123 — Raw wave events and coverage N=11

**Result.** Across segments 1 and 100: raw events 11,596,175→11,595,257; distinct struck coordinates 6,063,099→6,489,474; collision excess 5,533,076→5,105,783.

**Domain / hypotheses.** Finite N=11 raw-strike audit, complete square-root detection horizon.

**Derivation or evidence.** Each reported collision excess equals raw events minus distinct coverage.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-124 — Raw wave transfer decomposition N=11

**Result.** Δraw events=-918; Δdistinct=+426,375; Δcollision excess=-427,293.

**Domain / hypotheses.** N=11, 1→100 finite WaveSet comparison.

**Derivation or evidence.** Subtract exact source-reported endpoints; Δevents=Δdistinct+Δcollision.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-125 — N=11 q=13 phase-count versus coordinates

**Result.** At h=11, both q=13 raw sets have 638,031 hits but are disjoint; aggregate raw turnover is 1,276,062.

**Domain / hypotheses.** N=11, j=1→12.

**Derivation or evidence.** q∤11 gives disjointness while independent H counts happen to agree.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-126 — N=11 q=13 exact relative-coordinate return

**Result.** At h=13, q=13 raw loss, gain, and turnover all equal zero, and H_13=638,031 at both waves.

**Domain / hypotheses.** N=11, j=1→14.

**Derivation or evidence.** q|h implies exact identical raw coordinate sets.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-127 — N=11 raw union adjacent turnover

**Result.** At j=1→2 the distinct raw aggregate loss was 1,598,619 and gain 1,662,013; turnover 3,260,632.

**Domain / hypotheses.** N=11, complete square-root detection horizon and relative coordinate mapping.

**Derivation or evidence.** Disjoint loss/gain count arithmetic; totals match Milestone-4 prime/composite transitions.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

#### PR-021-128 — N=10 raw union adjacent turnover

**Result.** Reported aggregate raw union turnover from j=1→2 is 336,981, about 40.63% of Q_A.

**Domain / hypotheses.** N=10, complete detection horizon and relative coordinate mapping.

**Derivation or evidence.** Source-reported raw aggregate mask census.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S08,S09.

### E. Step-6X–16 paired MUR and degenerate SS controls

#### PR-021-129 — Reproduced Step-6X–14 orchestration

**Result.** The v1.5 orchestrator reports 24 PASS stages in 151.50 seconds.

**Domain / hypotheses.** 2026-10-04 local finite run, max E 5,000,000, full integrity E≤1,250,000, 120 prescan, 12 Step-6, 6 advanced targets.

**Derivation or evidence.** Dated source-reported reproduction receipt.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11,S12.

#### PR-021-130 — Step-6 paired integrity population

**Result.** All V6.0–V6.4 constructions agreed for 12 listed control targets: 512,542,1042,761378,808942,935092,999506,1000000,1023036,1023038,1216612,1249710.

**Domain / hypotheses.** 2026-10-04 reproduced Step-6 finite controls.

**Derivation or evidence.** Source-reported exact cross-construction target comparison.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-131 — V7–V14 promoted sample validation

**Result.** V7–V14 reported PASS for E=512,542,1042,1000000,1023038,1216612.

**Domain / hypotheses.** Reproduced six-target advanced chain.

**Derivation or evidence.** Source-reported advanced finite audit statuses.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-132 — Hardest promoted source-survivor ratio

**Result.** E=1,216,612 gave 4,799/43,452≈0.1104437 as the lowest promoted survivor ratio.

**Domain / hypotheses.** Six-target V7–V14 audited subset.

**Derivation or evidence.** Source-reported finite ratio in promoted target ranking.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-133 — Exact pivot channel equality at E=1,023,038

**Result.** At this target, P*=17#=510,510 and final bulk length H=510,510; each allowed residue channel contains one physical cell.

**Domain / hypotheses.** E=1,023,038, Step 10 pivot.

**Derivation or evidence.** Physical interval length equals the wheel period.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-134 — Pivot cover count at E=1,023,038

**Result.** 22,275 initial channels split into 18,139 covered and 4,136 uncovered bulk; with 18 prime anchors, total survivors 4,154.

**Domain / hypotheses.** Finite Step-10 exact pivot ledger.

**Derivation or evidence.** 22,275−18,139=4,136 and 4,136+18=4,154.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-135 — Cube paired population E=1,000,000

**Result.** C=12,843; PP=5,402; PS=5,833; SS=1,608; exact intersection moments (H0,H1,H2,H3,H4)=(12843, 18098, 15481, 6432, 1608).

**Domain / hypotheses.** Finite cube lower-wave candidate population for E=1,000,000.

**Derivation or evidence.** C=PP+PS+SS and H0−H1+H2−H3+H4=PP, checked on reported integers.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-136 — Cube paired population E=1,023,038

**Result.** C=9,871; PP=4,154; PS=4,539; SS=1,178; exact intersection moments (H0,H1,H2,H3,H4)=(9871, 13747, 11526, 4655, 1159).

**Domain / hypotheses.** Finite cube lower-wave candidate population for E=1,023,038.

**Derivation or evidence.** C=PP+PS+SS and H0−H1+H2−H3+H4=PP, checked on reported integers.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-137 — Cube paired population E=1,216,612

**Result.** C=11,266; PP=4,799; PS=5,148; SS=1,319; exact intersection moments (H0,H1,H2,H3,H4)=(11266, 15571, 13061, 5276, 1319).

**Domain / hypotheses.** Finite cube lower-wave candidate population for E=1,216,612.

**Derivation or evidence.** C=PP+PS+SS and H0−H1+H2−H3+H4=PP, checked on reported integers.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-138 — Degenerate square states at E=1,023,038

**Result.** SS−H4=19: 15 left-square and four right-square states, with zero shared-factor states.

**Domain / hypotheses.** Finite V14 cube classification at E=1,023,038.

**Derivation or evidence.** 1178−1159=19; source records unique degeneration allocation.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-139 — Four-distinct SS at E=1,216,612

**Result.** All 1,319 SS states are generic four-distinct: SS=H4=1,319.

**Domain / hypotheses.** Finite V14 cube classification at E=1,216,612.

**Derivation or evidence.** Direct equality in the reported cube moments.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-140 — Resonant SS degeneracy E=425,042

**Result.** SS=508; H4=480; degenerate SS=28; distinct shared-factor radii=16; left-square=11; right-square=3.

**Domain / hypotheses.** Finite V13/V14 resonant target E=425,042.

**Derivation or evidence.** Source-reported square/shared census; shared+left-square+right-square equals the non-H4 count.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-141 — Resonant SS degeneracy E=761,378

**Result.** SS=873; H4=842; degenerate SS=31; distinct shared-factor radii=16; left-square=12; right-square=5.

**Domain / hypotheses.** Finite V13/V14 resonant target E=761,378.

**Derivation or evidence.** Source-reported square/shared census; shared+left-square+right-square equals the non-H4 count.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-142 — Resonant SS degeneracy E=808,942

**Result.** SS=959; H4=922; degenerate SS=37; distinct shared-factor radii=37; left-square=0; right-square=0.

**Domain / hypotheses.** Finite V13/V14 resonant target E=808,942.

**Derivation or evidence.** Source-reported square/shared census; shared+left-square+right-square equals the non-H4 count.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S11.

#### PR-021-143 — Resonant midpoint prime factorization

**Result.** 761,378=2·617²; 808,942=2·631·641; 425,042=2·461².

**Domain / hypotheses.** Exact integer factorization of three Step-13/14 resonant controls.

**Derivation or evidence.** Integer multiplication and prime checks for listed factors.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S11.

#### PR-021-144 — Shared-factor SS reduction

**Result.** For tail prime r|E with r≥z, shared-r SS states correspond bijectively to prime pairs a+b=E/r, a,b≥z, a≤b, by (L,U,R)=(ra,rb,r(b−a)/2).

**Domain / hypotheses.** Cube cutoff z³>E−2, both L and U semiprimes with common tail prime r, even E.

**Derivation or evidence.** Divide endpoints by shared r; reconstruct radius from their difference.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10,S11.

#### PR-021-145 — Shared-factor class overlap localization

**Result.** If a cube SS state shares two different primes r,s across both endpoints, then L=U=rs and E=2rs, R=0.

**Domain / hypotheses.** Two distinct shared tail primes and both endpoints semiprime.

**Derivation or evidence.** Each endpoint containing r and s has exactly these two prime factors.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10,S11.

#### PR-021-146 — Reduced-target cube inequality

**Result.** For even E, odd prime z, z³>E−2, tail prime r≥z dividing E, integer T=E/r satisfies T<z².

**Domain / hypotheses.** Even E; odd z; z≥3; integer r|E.

**Derivation or evidence.** E≤z³+1 gives T≤floor(E/z)≤z², while T even and z² odd.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S11.

#### PR-021-147 — Reduced Lighthouse prime closure

**Result.** An integer a with z≤a<z² and no prime divisor p<z is prime.

**Domain / hypotheses.** Prime z≥2, integer a≥2.

**Derivation or evidence.** Any composite a has a prime factor ≤√a<z.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10,S11.

#### PR-021-148 — Reduced paired structural = prime pairs

**Result.** RedCand_z(T) with z≤a≤T/2 and both a,T−a free of primes p<z consists precisely of reduced prime-pair endpoints.

**Domain / hypotheses.** T=E/r<z², both endpoints ≥z, cube tail assumptions.

**Derivation or evidence.** Apply the reduced Lighthouse prime-closure lemma independently to both endpoints.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S11.

#### PR-021-149 — Reduced shared class E=425,042, r=461

**Result.** T=E/r=922; z=79; |RedCand_z(T)|=16, matching the source shared class count 16.

**Domain / hypotheses.** Finite Step-15 shared-r structural evaluation at E=425,042.

**Derivation or evidence.** Independent reduced candidate/actual shared enumeration is reported equal.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-150 — Reduced shared class E=761,378, r=617

**Result.** T=E/r=1,234; z=97; |RedCand_z(T)|=16, matching the source shared class count 16.

**Domain / hypotheses.** Finite Step-15 shared-r structural evaluation at E=761,378.

**Derivation or evidence.** Independent reduced candidate/actual shared enumeration is reported equal.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-151 — Reduced shared class E=808,942, r=631

**Result.** T=E/r=1,282; z=97; |RedCand_z(T)|=20, matching the source shared class count 20.

**Domain / hypotheses.** Finite Step-15 shared-r structural evaluation at E=808,942.

**Derivation or evidence.** Independent reduced candidate/actual shared enumeration is reported equal.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-152 — Reduced shared class E=808,942, r=641

**Result.** T=E/r=1,262; z=97; |RedCand_z(T)|=18, matching the source shared class count 18.

**Domain / hypotheses.** Finite Step-15 shared-r structural evaluation at E=808,942.

**Derivation or evidence.** Independent reduced candidate/actual shared enumeration is reported equal.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-153 — Two shared-prime union at E=808,942

**Result.** Shared-r class sizes 20 for r=631 and 18 for r=641 overlap once at R=0; union count 37.

**Domain / hypotheses.** E=2·631·641, finite Step-15 cube shared classes.

**Derivation or evidence.** Inclusion–exclusion 20+18−1=37, matching shared SS count.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-154 — Raw square rail capacity

**Result.** Every tail-prime square q² determines at most one radius in an ordered paired target frame.

**Domain / hypotheses.** Fixed even E and q prime in the permitted tail range.

**Derivation or evidence.** The square endpoint value fixes L or U and thus R=|q²−M|.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S11.

#### PR-021-155 — Reduced square external envelope

**Result.** Square SS states are contained in q with z≤q≤y_F, E−q²≥z², and p∤(E−q²) for each prime p<z.

**Domain / hypotheses.** Cube-tail SS states; candidate endpoint E−q² semiprime.

**Derivation or evidence.** The other endpoint is a lower-filter-safe product of at least two tail factors.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S11.

#### PR-021-156 — Degenerate SS square-envelope E=425,042

**Result.** Actual SS−H4=28; raw square cap=97; refined square-safe envelope=38; distinct shared structural population=16.

**Domain / hypotheses.** Finite Step-16/16.1 controls at E=425,042.

**Derivation or evidence.** Source-reported structural cap comparison; E=808,942 closes exactly with shared-class overlap correction.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-157 — Degenerate SS square-envelope E=761,378

**Result.** Actual SS−H4=31; raw square cap=126; refined square-safe envelope=51; distinct shared structural population=16; refined union slack=35.

**Domain / hypotheses.** Finite Step-16/16.1 controls at E=761,378.

**Derivation or evidence.** Source-reported structural cap comparison; E=808,942 closes exactly with shared-class overlap correction.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

#### PR-021-158 — Degenerate SS square-envelope E=808,942

**Result.** Actual SS−H4=37; raw square cap=130; refined square-safe envelope=0; distinct shared structural population=37; refined union slack=0.

**Domain / hypotheses.** Finite Step-16/16.1 controls at E=808,942.

**Derivation or evidence.** Source-reported structural cap comparison; E=808,942 closes exactly with shared-class overlap correction.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10,S11.

### F. Step-17/18 cube Lighthouse and Bonferroni identities

#### PR-021-159 — Cube four-distinct tail incidence ceiling

**Result.** A paired physical state with both endpoints surviving the cube lower-prime filter has at most four distinct proper tail-prime zero fibers.

**Domain / hypotheses.** Cube cutoff z³>E−2, endpoints physical >1; prime self-zero is terminal rather than a proper obstruction.

**Derivation or evidence.** A rough composite endpoint has at most two prime factors counted with multiplicity; at most two per endpoint.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-160 — Intersection moment representation

**Result.** H_j=Σ_{m=0}^4 binom(m,j) C_m, where C_m is the count of candidates with exactly m distinct proper tail-prime zero fibers.

**Domain / hypotheses.** Finite cube paired candidate population; m≤4.

**Derivation or evidence.** Each m-fold incident state contributes one to each j-subset of its m distinct fibers.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-161 — Cube full alternating inclusion–exclusion

**Result.** PP=H0−H1+H2−H3+H4.

**Domain / hypotheses.** Finite physical cube candidate set and H_j proper obstruction incidence moments.

**Derivation or evidence.** For m≥1, Σ_{j=0}^m (−1)^j binom(m,j)=0; m=0 contributes one.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10,S11.

#### PR-021-162 — Generic fourth moment interpretation

**Result.** H4=C4 equals the generic SS shell with four distinct proper tail-prime factors.

**Domain / hypotheses.** Cube cutoff; proper tail-factor incidence over both endpoints.

**Derivation or evidence.** Choose-four from a four-distinct incidence state contributes exactly once, and all smaller incidence degrees contribute zero.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10,S11.

#### PR-021-163 — Third-order Bonferroni identity

**Result.** B3:=H0−H1+H2−H3 equals PP−H4.

**Domain / hypotheses.** Same cube physical paired candidate population; signed integers for full arithmetic.

**Derivation or evidence.** Subtract H4 from exact alternating IE4 equality.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-164 — Conditional Bonferroni Goldbach certificate

**Result.** B3>0 implies PP>0.

**Domain / hypotheses.** Every B3, PP, H4 is counted over the same exact finite candidate domain; H4≥0.

**Derivation or evidence.** PP=B3+H4.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-165 — V1.7 structural run receipt

**Result.** The Step-6X–16 v1.7 orchestrator reports 26 PASS stages in about 166.64 seconds with no validation failures.

**Domain / hypotheses.** 2026-10-04; max E=5,000,000, full-integrity ceiling 1,250,000, 120 prescan, 12 Step-6, 8 chained controls.

**Derivation or evidence.** Dated source-reported finite orchestration status.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-166 — Step-17 broad Bonferroni validation

**Result.** All 120 prescan controls had B3>0, with zero Step-17 failures.

**Domain / hypotheses.** Stratified source-reported target matrix up to less than 5,000,000.

**Derivation or evidence.** Source-reported third-order exact moment computations.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-167 — Worst observed Step-17 H4 ratio

**Result.** At E=3,279,724, PP=13,292, H4=4,150, B3=9,142; observed H4/PP≈0.312218.

**Domain / hypotheses.** Worst selected ratio across 120 stratified Step-17 controls.

**Derivation or evidence.** PP−H4=9,142; ratio from finite reported counts.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-168 — H4 non-coalescence with target

**Result.** For generic H4 and each tail prime p dividing either endpoint, p∤E.

**Domain / hypotheses.** L+U=E; four distinct tail factors split two per endpoint.

**Derivation or evidence.** If p divides E and one endpoint, p divides the other, violating four-distinct incidence.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-169 — H4 non-coalescence with midpoint

**Result.** For odd tail p in H4, p∤M when E=2M.

**Domain / hypotheses.** Generic H4 and odd p.

**Derivation or evidence.** p∤E and p odd imply p∤M.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-170 — H4 GPF-side incidence observations

**Result.** At the reported E=761378,808942,1000000,1023038,1216612, the GPF-side above-frontier fraction was approximately 0.3661,0.3628,0.3623,0.3611,0.3548.

**Domain / hypotheses.** Finite five-target H4 GPF/LPF incidence classification.

**Derivation or evidence.** Source-reported fraction of factor incidences above √(E−2).

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-171 — Cube Lighthouse factor-box identity

**Result.** {n:z≤n<z² and every prime p<z has p∤n}={prime n:z≤n<z²}.

**Domain / hypotheses.** Prime z≥2, positive integer n.

**Derivation or evidence.** An unexcluded composite would have a prime divisor below z, contrary to predicate.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-172 — H4 bilinear reconstruction

**Result.** H4 corresponds to ordered quadruples (q,a,r,b) in the cube safe-box with four pairwise distinct entries, q≤a, r≤b, qa+rb=E, qa≤rb.

**Domain / hypotheses.** Cube cutoff and physical ordered paired endpoints.

**Derivation or evidence.** Each factor-box element is prime; pairs multiply to two semiprimes; reciprocal factorization is unique up to ordered convention.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-173 — Step-18 structural H4 finite reconciliation

**Result.** V18 factor-box reconstruction reproduced the V17 H4 count for all 120 prescan targets with zero mismatches.

**Domain / hypotheses.** Stratified prescan through E<5,000,000; independent structural factor-box and cube H4 computations.

**Derivation or evidence.** Source-reported target-by-target cross-reconstruction comparison.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-174 — Step-18 H4 count E=761,378

**Result.** Structural cube Lighthouse box count H4=842, exactly matching the direct H4 source count.

**Domain / hypotheses.** Finite target E=761,378 in V17/V18 audit.

**Derivation or evidence.** Reported equality between independent factor-box and direct factor-classification engines.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-175 — Step-18 H4 count E=808,942

**Result.** Structural cube Lighthouse box count H4=922, exactly matching the direct H4 source count.

**Domain / hypotheses.** Finite target E=808,942 in V17/V18 audit.

**Derivation or evidence.** Reported equality between independent factor-box and direct factor-classification engines.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-176 — Step-18 H4 count E=1,000,000

**Result.** Structural cube Lighthouse box count H4=1,608, exactly matching the direct H4 source count.

**Domain / hypotheses.** Finite target E=1,000,000 in V17/V18 audit.

**Derivation or evidence.** Reported equality between independent factor-box and direct factor-classification engines.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-177 — Step-18 H4 count E=1,023,038

**Result.** Structural cube Lighthouse box count H4=1,159, exactly matching the direct H4 source count.

**Domain / hypotheses.** Finite target E=1,023,038 in V17/V18 audit.

**Derivation or evidence.** Reported equality between independent factor-box and direct factor-classification engines.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-178 — Step-18 H4 count E=1,216,612

**Result.** Structural cube Lighthouse box count H4=1,319, exactly matching the direct H4 source count.

**Domain / hypotheses.** Finite target E=1,216,612 in V17/V18 audit.

**Derivation or evidence.** Reported equality between independent factor-box and direct factor-classification engines.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-179 — Step-18 largest observed H4

**Result.** Largest H4 census in the 120-target Step-18 source matrix was 18,015.

**Domain / hypotheses.** Finite source-reported Step-18 120-target control matrix.

**Derivation or evidence.** Maximum over source reported selected sample results.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-180 — Step-18 owner-pair multiplicity maximum

**Result.** Maximum sampled generic H4 states per ordered LPF owner pair (q,r) was eight.

**Domain / hypotheses.** Finite Step-18 120-target matrix.

**Derivation or evidence.** Source-reported per-owner-pair occupancy maximum.

**Evidence class:** FINITE AUDIT (SOURCE REPORTED). **Sources:** S10.

#### PR-021-181 — Hidden GPF pair uniqueness

**Result.** For H4 with distinct a,b>√E and LPFs q,r<√E, the ordered GPF pair (a,b) fixes q,r uniquely under aq+br=E.

**Domain / hypotheses.** a,b distinct primes above √E, q,r positive primes below √E, physical bilinear equation.

**Derivation or evidence.** Two solutions imply b|(q−q′), with |q−q′|<b, hence q=q′; similarly r=r′.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-182 — Hidden GPF congruence selector

**Result.** q≡Ea⁻¹ (mod b) has a unique representative 0<q<b when a,b are distinct primes and b>√E.

**Domain / hypotheses.** Generic H4 two-hidden-GPF regime with equation aq+br=E.

**Derivation or evidence.** a invertible modulo b; uniqueness of residue representative.

**Evidence class:** EXACT ARITHMETIC. **Sources:** S10.

#### PR-021-183 — Independent cube Lighthouse box checks

**Result.** For each prime z∈{3,5,7,11,13,17,19,23} and all integers n with z≤n<z², the lower-prime avoidance predicate agreed with primality (1,454 cases).

**Domain / hypotheses.** Finite explicitly listed factor-box range, exact integer computation.

**Derivation or evidence.** Independent Python sympy.primerange/isprime exhaustive comparison.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S10,S11.

#### PR-021-184 — Independent bounded Bonferroni census

**Result.** For 298 even targets E=6,8,…,600, cube-cutoff candidate counts satisfied PP=H0−H1+H2−H3+H4 and B3=PP−H4.

**Domain / hypotheses.** Physical radius 0≤R≤E/2−2, endpoints ≥2, cube lower-prime filter, proper-factor incidence.

**Derivation or evidence.** Independent exact Python factorization/primality enumeration with candidate-wise binomial moments.

**Evidence class:** INDEPENDENT FINITE CHECK. **Sources:** S10.

## Classification and verification notes

**Source-report versus arithmetic proof.** The finite script audits and their recorded PASS statuses are source-reported executions. The exact arithmetic entries state derivations from their explicit hypotheses. The source-designated Lean theorem candidates in the October 4 checkpoints are research formalization targets.

**Population scope.** Wave Milestone 2–4 survivor values are **one-sided** prime-survivor counts in factorial WaveSets. Step-6X–18 survivor values are **paired MUR/Goldbach** counts in the physical complemented target frame, including source-level lower-prime endpoint exception handling. Raw hit event totals, unique raw coverage, and LPF first-owner counts use distinct event/coordinate definitions and retain their source-specific scopes.

**Cube proof interface.** The demonstrated exact identity `B3=PP−H4` isolates the generic four-distinct semiprime shell. The 120-target checks establish the source-reported finite positivity of B3 on that matrix. The project-wide universal strict inequality is recorded in the sources as a future theorem target.

**Independent review checks.** `/mnt/data/_batch021_checks.py` checked four factorial/primorial controls, the full raw q-phase cycles at N=5 and N=7 for q<40, 1,454 cube safe-box candidates for z∈{3,5,7,11,13,17,19,23}, and 298 physical even-target Bonferroni populations E=6 through 600. These independently computed checks are separately labeled above.

**Provenance.** Each source-register entry links to the exact file in the dated LedgerLog batch manifest; checkpoint JSON documents were read as JSON records, including the UTF-8 BOM in S06.

**Record total:** 184. **Source count:** 12. **Manifest allocation:** 158,308 bytes.

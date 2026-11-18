# Batch 008 — Verified Arithmetic and Theorem Records

**Work project:** 5UP ProjectReview  
**Batch:** 008 of 057  
**Source dates:** 2026-09-21  
**Source population:** 12 LedgerLog entries, including nine Markdown records and three JSON idea ledgers; 98,735 inventory bytes  
**Record policy:** Affirmative mathematical statements, explicit source-defined domains and variables, algebraic proofs, source-reported formal evidence, and declared finite validation carriers.

## 1. Source register

- **S01** [2026-09-21__README(1)__lib-9ac6d132.md](https://drive.google.com/file/d/16A1dKvXXqqLzHsw9MZyBgGE-bUOgvcUZ/view)
- **S02** [2026-09-21__Pasted markdown__lib-00fe7ae3.md](https://drive.google.com/file/d/1w9PFNqQcwq3cMNfgRQAOd04VpTgW346D/view)
- **S03** [5UP_Mod_Space_Recent_Research_Review_2026-09-21__lib-091a7fd2.md](https://drive.google.com/file/d/1bKb1rIbM6TxxAaB-lnl5K8N2l9xd9OSG/view)
- **S04** [5iBER_V4_Results_and_V4_1_Transition_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1UrtyNIc0UYp0FL9SviTWIh66n5nSNqrl/view)
- **S05** [5UP_5iBER_Primorial_Lattice_Phase_Alignment_Ideas_2026-09-21.json](https://drive.google.com/file/d/1--ij0b7D299NDHIIxhTiPKFHmcBboJqM/view)
- **S06** [5UP_5iBER_Primorial_Lattice_Phase_Alignment_Addendum_2026-09-21.md](https://drive.google.com/file/d/1_WuJfzgo1yAvyTK9aBSAhuMzyZzdtUxb/view)
- **S07** [5UP_V3_1_Primorial_Lattice_Runs_7_10_Ideas_2026-09-21.json](https://drive.google.com/file/d/1zIxZTSO3V7CdTMw8X2TdVNJhGLhj-mvs/view)
- **S08** [5UP_V3_1_Primorial_Lattice_Runs_7_10_2026-09-21.md](https://drive.google.com/file/d/1FH_NuMS8ZIypzi--ysF3aTd3mntg-HNH/view)
- **S09** [5UP_Affine_Modular_Scan_v3_1_Primorial_Target_Lattice_2026-09-21.md](https://drive.google.com/file/d/1GVcNtiU3cZKeEfJsIA2TeSHAnPshCCEt/view)
- **S10** [5UP_Affine_Goldbach_Sweep_v2_Update_2026-09-21.md](https://drive.google.com/file/d/19FdaASS5JFNd0L9k2CJTOjfSt68OcwIk/view)
- **S11** [5UP_Exponential_Modular_Space_Gemini_Conversation_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1ZT41eY539GWIZ93GvnEcOJB8Vvd4H6Ry/view)
- **S12** [5UP_Exponential_Modular_Space_Gemini_Ideas_2026-09-21.json](https://drive.google.com/file/d/15s_S17DfCT7upjHjgRlAaANyQ8BZrDwp/view)

## 2. Variable dictionary and domain rules

### 2.1 Fixed-target and canonical affine source

| Symbol | Definition and type |
|---|---|
| `E` | Even Goldbach target; in the affine scanner, positive and typically `E>=4` |
| `M_mid=E/2` | Midpoint of the even target; an integer distinct from the affine coefficient |
| `s` | Affine candidate **source integer**, `s=m B^e+C`; for source-prime OMC rows `s` is prime |
| `c` | Complement of the source, `c=E-s`; a strict physical candidate uses `3<=s<M_mid` when specified |
| `B` | Fixed positive integer base, typically `B=30=2·3·5` |
| `m` or `m_aff` | Nonnegative/positive **affine coefficient**, `m>=1` in scaled layers; canonical scaled states require `B∤m` |
| `e` | Integer source exponent, `e>=1` in scaled layers, or `e=0` for a declared low-prefix state |
| `C` | Base residue/affine offset, `0<=C<B` |
| `r` | Prime modular owner / stage modulus, distinct from the candidate source `s` and affine coefficient `m` |
| `O_E(s)` | Complement active-owner set `\{r prime: r^2<=c, r|c\}` when `c>=2` |
| `d_E(s)` | Number of **distinct** active prime owners of complement `c` |
| `
u_r(E)` | Number of paired **raw** forbidden residue classes mod `r`: one if `r|E`, two otherwise (for odd `r`); distinct from prime valuation `v_r(n)` |
| `N_r` | First-owner losses at owner-prime stage `r` on the **specified** universe |
| `C_{r^-}` or `S_r` | Surviving candidates immediately before owner stage `r` on the same universe |
| `\mathcal R_r` | Stage residual `N_r-(
u_r(E)/r)C_{r^-}`; integer numerator `\delta_r=rN_r-
u_r(E)C_{r^-}` |
| `K,U,G` | On a specified source-prime ledger: starting source-prime count, distinct blocked complements, prime complements; `K=U+G` when the complete owner set is used |
| `T_5` | Fifth-order inclusion–exclusion union expression; `T_5-U` is its exact depth-weighted excess |

**Universe rule.** A target's V4 affine OMC source population is the prime subset of its declared generated `m,e,C` states (plus explicitly recorded prefix/endpoint exceptions). A FiberSpace physical paired population consists of all parity-valid unordered endpoint pairs for that target, under its own proper-divisor and diagonal conventions. Counts and stage variables below always name their own universe.

### 2.2 Target-lattice and scanner metadata

| Symbol | Definition and type |
|---|---|
| `A_lat` | Integer target lattice anchor, distinct from any earlier `A=r^a` owner power and from the raw CRT stage main term |
| `L_lat` | Positive integer lattice step/stride, usually `2310` |
| `k` | Integer lattice target index, normally `k>=0` |
| `E_k=A_lat+k L_lat` | Even target at lattice index `k` |
| `r` | Prime factor of stride or higher-prime stage, as locally quantified |
| `m_max(E,e,C)` | Largest affine coefficient producing `s<=floor(E/2)` for a fixed exponent and offset |
| `ord_r(B)` | Multiplicative order of `B mod r`, defined when `gcd(B,r)=1` |
| `\mathscr C_B(E)` | Raw paired-wheel legal offset set in `\{0,...,B-1\}` |
| `S_states(E)` | Number of scanner-generated **canonical scaled affine states** under a specified finite configuration, distinct from any mathematical moment `S_j` |
| `
ho` | Partition fracture ratio, a rational number `
ho=B_frac/A_frac` (independent of the affine base `B`) |
| `K_min(E,
ho)` | Minimum distance to the first prime summand from the selected partition anchor; finite only when its witness set is populated |

For a phase comparison between anchors `A_1,A_2`, define `MATCH_d` as `A_1 ≡ A_2 (mod d)`. The `MATCH_30` and `MATCH_2310` predicates have distinct scopes.

### 2.3 5UP/5iBER typed index namespace

| Symbol | Definition |
|---|---|
| `I_α` | Index type/set of a procession family `α` |
| `S_α` | Typed arithmetic state space |
| `P_α:I_α→S_α` | Arithmetic state map |
| `B_C` | Common configuration index type |
| `π_α:B_C→I_α` | Projection/selection map into a procession index type |
| `Σ_C(b)` | Compatible product of state values `P_α(π_α(b))` |
| `\mathscr B` | Disjoint union of tagged procession-state graphs |
| `R_λ` | Explicit relation over the typed state bundle; here `λ` labels a relation, distinct from the fracture `
ho` |

---
## 3. Universal affine, modular and phase identities

### PR-008-001 — Canonical affine state reconstruction

**Classification:** Universal exact arithmetic  
**Statement / hypotheses.** For integers `B>=2`, `e>=1`, `0<=C<B`, `m>=1`, with `B∤m`, set `s=mB^e+C`. Then `s mod B=C` and `m=(s-C)/B^e`. For a fixed `s>=B`, the maximal exponent `e>=1` for which `B^e|(s-C)` is uniquely determined, and the corresponding `m` satisfies `B∤m`.

**Derivation / evidence.** Euclidean division by `B` gives residue `C`. If `s-C>0`, repeated division by `B` terminates uniquely when the remaining positive quotient is coprime to the single factor `B` in the sense `B∤m`.

**Scope:** Every positive scaled state `s>=B` with nonzero `s-C` and its unique residue `C`.  
**Sources:** S04, S09, S10.

### PR-008-002 — Explicit low-prefix affine encoding

**Classification:** Universal exact integer reconstruction  
**Statement / hypotheses.** For `0<=s<B` the prefix state `(m,e,C)=(0,0,s)` reconstructs `s=0·B^0+s` with `0<=C<B`.

**Derivation / evidence.** Substitution into the affine equation.

**Scope:** Integer prefix `0<=s<B`; the physical prime-source population uses `s>=2`.  
**Sources:** S10.

### PR-008-003 — Affine exponent-shift equivalence

**Classification:** Universal exact arithmetic  
**Statement / hypotheses.** For any integer `m>=1`, `B>=2`, and `e>=1`, `(mB)B^e+C=mB^{e+1}+C`. Under the canonical rule `B∤m`, a scaled number has one canonical `(m,e,C)` representation.

**Derivation / evidence.** Associativity of integer multiplication; maximal extraction of `B` powers fixes the unique exponent and coefficient.

**Scope:** All canonical scaled affine states.  
**Sources:** S04, S10.

### PR-008-004 — Exact target-local affine half-domain bound

**Classification:** Universal exact floor inequality  
**Statement / hypotheses.** Fix even `E`, `B>=2`, `e>=1`, `0<=C<B`, and `m>=1`. Then `s=mB^e+C<=E/2` holds exactly when `m <= floor((floor(E/2)-C)/B^e)`; integer `m` is additionally restricted by the canonical rule `B∤m`.

**Derivation / evidence.** Solve the inequality after subtracting `C` and dividing by positive `B^e`; the right-side floor is the greatest admissible integer coefficient.

**Scope:** Every even target, selected exponent and offset family.  
**Sources:** S04, S06, S09.

### PR-008-005 — Locked base-prime residue for scaled sources

**Classification:** Universal exact congruence  
**Statement / hypotheses.** If `r` is prime and `r|B`, then for every `e>=1` and integer `m`, `s=mB^e+C ≡ C (mod r)`.

**Derivation / evidence.** The product `mB^e` is divisible by `r`.

**Scope:** All affine scaled layers with a prime dividing the base.  
**Sources:** S04, S09, S10, S11.

### PR-008-006 — Raw paired-source offset criterion

**Classification:** Universal exact modular equivalence  
**Statement / hypotheses.** For even target `E`, scaled source `s=mB^e+C` with `e>=1`, and every prime `r|B`, both raw endpoint residues are nonzero modulo `r` exactly when `C ≠0 (mod r)` and `C ≠ E (mod r)`.

**Derivation / evidence.** Use `s≡C (mod r)` and `E-s≡E-C (mod r)`.

**Scope:** All prime factors of base `B`, at the raw divisibility level.  
**Sources:** S09, S10, S11, S12.

### PR-008-007 — Prime-power base-wheel legal-class cardinality

**Classification:** Universal exact CRT count  
**Statement / hypotheses.** For each `r^a||B` with prime `r` and `a>=1`, let `ν_r(E)=1` when `r|E`, otherwise `2`, and define `\mathscr C_B(E)` as raw offset classes avoiding `0` and `E mod r` for every `r|B`. Then `|\mathscr C_B(E)| = ∏_{r^a||B} r^{a-1}(r-ν_r(E))`.

**Derivation / evidence.** Each forbidden residue modulo `r` has `r^{a-1}` lifts modulo `r^a`. CRT multiplies independent allowed class counts for distinct prime-power factors of `B`.

**Scope:** Every integer base `B>=2` and even target `E` for which raw paired offsets are formed.  
**Sources:** S09, S10.

### PR-008-008 — Prime-endpoint properness policy

**Classification:** Universal exact arithmetic classification  
**Statement / hypotheses.** If a prime endpoint equals owner prime `r`, divisibility `r|r` is an endpoint-equality event. For any integer endpoint `x>r` with prime `r|x`, the divisor `r` is proper and `x` is composite.

**Derivation / evidence.** Prime `r` has divisors `1,r`; for `x>r`, the two integers `r` and `x` are distinct proper/whole factors.

**Scope:** All integer endpoints `x>=2`, prime owner `r`; the physical sieve uses this classification.  
**Sources:** S03, S04, S10.

### PR-008-009 — Independent raw-wheel E=100000 calculation

**Classification:** Explicit finite exact arithmetic  
**Statement / hypotheses.** At `E=100000` and base `B=30=2·3·5`, the raw paired-wheel legal offset set is `{11,17,23,29}`, with cardinality `4=(2-1)(3-2)(5-1)`.

**Derivation / evidence.** The forbidden classes are residue `0` modulo 2, residues `0,1` modulo 3 and residue `0` modulo 5. CRT admits the four listed representatives in `[0,29]`.

**Scope:** The stated exact target and base.  
**Sources:** S10.

### PR-008-010 — Finite affine v2 candidate and exception audit

**Classification:** Source-reported finite validated count  
**Statement / hypotheses.** For `E=100000`, `B=30`, `2<=s<=50000`, S10 records `6666` raw affine-wheel candidates, with canonical exponent counts `4` prefix, `6442` at `e=1`, `216` at `e=2`, and `4` at `e=3`. The physical prime-endpoint exception source is `s=3`, giving `6667` base-wheel physical survivors.

**Derivation / evidence.** The reported independent complete integer scan matches the four offset classes and the raw/exception partition: `4+6442+216+4=6666`, `6666+1=6667`.

**Scope:** Exact fixed target/base and declared complete integer source interval in S10.  
**Sources:** S10.

### PR-008-011 — Affine high-prime source strike phase

**Classification:** Universal exact modular equivalence  
**Statement / hypotheses.** For prime `r∤B`, `e>=1`, and integer `m`, source `s=mB^e+C` satisfies `r|s` exactly when `m≡-C(B^e)^{-1} (mod r)`.

**Derivation / evidence.** As `gcd(B^e,r)=1`, multiply `mB^e≡-C` by the unique modular inverse of `B^e`.

**Scope:** Every prime `r∤B` and every affine source scale.  
**Sources:** S04, S11.

### PR-008-012 — Affine reflected-complement strike phase

**Classification:** Universal exact modular equivalence  
**Statement / hypotheses.** For prime `r∤B`, even `E`, and affine source `s=mB^e+C`, `r|(E-s)` exactly when `m≡(E-C)(B^e)^{-1} (mod r)`.

**Derivation / evidence.** The congruence `E-(mB^e+C)≡0` is equivalent to `mB^e≡E-C`; invert `B^e` modulo `r`.

**Scope:** Every prime `r∤B` and source `s` in the specified physical interval.  
**Sources:** S04, S06.

### PR-008-013 — Invertible affine coefficient phase permutation

**Classification:** Universal finite-field bijection  
**Statement / hypotheses.** For prime `r∤B`, fixed `e,C`, the map `m mod r ↦ (mB^e+C) mod r` permutes all `r` residue classes.

**Derivation / evidence.** Multiplication by the invertible element `B^e mod r` followed by addition of `C mod r` is a bijection.

**Scope:** Every prime `r∤B`; a complete residue block in affine coefficient `m`.  
**Sources:** S04, S11, S12.

### PR-008-014 — Coprime exponent-orbit divisibility test

**Classification:** Universal exact cyclic-group statement  
**Statement / hypotheses.** For prime `r∤Bm`, fixed `m,C`, `r|(mB^e+C)` iff `B^e≡-C m^{-1} (mod r)`. If the right-side element belongs to the cyclic subgroup generated by `B mod r`, all admissible exponents form one congruence class modulo `ord_r(B)`.

**Derivation / evidence.** Multiply source congruence by `m^{-1}`; exponentiation is periodic on the cyclic subgroup generated by the unit `B mod r`.

**Scope:** Primes `r` coprime to `B m`, for positive integer `e`.  
**Sources:** S04, S06, S10.

### PR-008-015 — Exponent-orbit complement phase

**Classification:** Universal exact modular congruence  
**Statement / hypotheses.** For prime `r∤Bm`, `r|(E-mB^e-C)` iff `B^e≡(E-C)m^{-1} (mod r)`. Its exponent solutions, when present in the subgroup generated by `B`, lie in one residue class modulo `ord_r(B)`.

**Derivation / evidence.** Rearrange the complementary congruence, multiply by `m^{-1}`, and apply the multiplicative-order definition.

**Scope:** Any even target `E`, canonical scaled source, and `r∤Bm`.  
**Sources:** S03, S04, S06.

## 4. Exact target-phase lattice and aligned-anchor results

### PR-008-016 — Target-lattice phase invariance

**Classification:** Universal exact arithmetic  
**Statement / hypotheses.** For integers `A_lat`, positive `L_lat`, and any `k∈Z`, set `E_k=A_lat+kL_lat`. For every positive divisor `d|L_lat`, `E_k≡A_lat (mod d)`.

**Derivation / evidence.** Subtract `E_k-A_lat=kL_lat`, which is divisible by `d`.

**Scope:** Every integer target-lattice index, anchor and divisor of its stride.  
**Sources:** S05–S09.

### PR-008-017 — Same-stride cross-anchor congruence condition

**Classification:** Universal exact congruence equivalence  
**Statement / hypotheses.** For two target lattices `E_k^{(1)}=A_1+kL_lat` and `E_j^{(2)}=A_2+jL_lat`, their target residues modulo `d|L_lat` coincide exactly when `A_1≡A_2 (mod d)`.

**Derivation / evidence.** Both targets reduce to their respective anchors modulo `d`.

**Scope:** All same-stride target lattices, all divisors `d` of the stride.  
**Sources:** S05, S06.

### PR-008-018 — Five-prime 11# primorial stride

**Classification:** Explicit exact factorization  
**Statement / hypotheses.** The stride `L_lat=2310=2·3·5·7·11` is squarefree. Target lattice `E_k=A_lat+2310k` locks residues simultaneously modulo `2,3,5,7,11`.

**Derivation / evidence.** Factor 2310, then apply PR-008-016 to each prime divisor.

**Scope:** The 11# lattice family specified in S05–S09.  
**Sources:** S03–S09.

### PR-008-019 — Base-30 wheel-phase invariance along the 2310 lattice

**Classification:** Universal exact modular set identity  
**Statement / hypotheses.** If `B=30` divides target stride `L_lat`, then the raw legal paired base-wheel offset set `\mathscr C_B(E_k)` equals `\mathscr C_B(A_lat)` for all integer `k`.

**Derivation / evidence.** For every prime `r|B`, target residue `E_k mod r` equals anchor residue. The offset legality predicate in PR-008-006 therefore has identical truth values for each `C`.

**Scope:** Raw paired-wheel offset sets for base `30`, target strides divisible by `30`.  
**Sources:** S05–S09.

### PR-008-020 — Cross-decimal base-30 matching

**Classification:** Explicit finite residue comparison  
**Statement / hypotheses.** Anchors `100000` and `1000000` satisfy `100000≡1000000 (mod 30)` and their residue vectors on primes `(2,3,5)` both equal `(0,1,0)`.

**Derivation / evidence.** Difference `900000=30·30000` and direct modular reduction.

**Scope:** The two stated decimal anchors and base-30 phases.  
**Sources:** S03, S05, S06.

### PR-008-021 — Cross-decimal full 2310 residue vectors

**Classification:** Explicit finite residue comparison  
**Statement / hypotheses.** Modulo primes `(2,3,5,7,11)`, anchor `100000` has residue vector `(0,1,0,5,10)` and `1000000` has vector `(0,1,0,1,1)`. Their matching prime phases are exactly those of base `30`.

**Derivation / evidence.** Euclidean remainders listed in S05/S06 and the JSON phase register.

**Scope:** Exact pair of stated decimal anchors.  
**Sources:** S05, S06.

### PR-008-022 — Exact fully 2310-matched shifted anchor

**Classification:** Explicit arithmetic congruence  
**Statement / hypotheses.** Let `A_1=100000` and `A_2^*=1000900`. Then `A_2^*-A_1=900900=390·2310`, so both anchors generate the same residue class modulo 2310. Their lattice indices differ by 390 for corresponding targets.

**Derivation / evidence.** Integer multiplication `390·2310=900900`, with PR-008-017.

**Scope:** Exact indicated pair of anchors and target stride 2310.  
**Sources:** S03, S05, S06.

### PR-008-023 — Phase-alignment adjustment for an arbitrary target scale

**Classification:** Universal exact arithmetic  
**Statement / hypotheses.** Given anchor `A_1`, positive stride `L_lat`, and reference target scale `10^d`, choose `c=(A_1-10^d) mod L_lat` with `0<=c<L_lat`, and put `A_2=10^d+c`. Then `A_2≡A_1 (mod L_lat)`.

**Derivation / evidence.** By definition of Euclidean remainder, `c-(A_1-10^d)` is a multiple of `L_lat`.

**Scope:** Any positive stride `L_lat`, nonnegative exponent `d`, and integer anchor.  
**Sources:** S05, S06.

### PR-008-024 — Higher-prime target-phase cycle

**Classification:** Universal finite cyclic permutation  
**Statement / hypotheses.** If `r` is prime with `r∤L_lat`, the map `k mod r ↦ (A_lat+kL_lat) mod r` is a permutation of all `r` residue classes and repeats with exact period `r`.

**Derivation / evidence.** Multiplication by nonzero `L_lat mod r` is invertible; translation by `A_lat` is a bijection. The smallest positive index shift preserving every residue is `r`.

**Scope:** Every prime stage coprime to the target-lattice stride.  
**Sources:** S05, S06.

### PR-008-025 — Higher-prime complement-phase stage recurrence

**Classification:** Universal exact modular arithmetic  
**Statement / hypotheses.** Fix affine `B,e,C` and prime `r∤B`. Along `E_k=A_lat+kL_lat`, the complement strike coefficient phase `m_k≡(E_k-C)B^{-e} (mod r)` satisfies `m_{k+1}≡m_k+L_lat B^{-e} (mod r)`.

**Derivation / evidence.** Apply PR-008-012 for consecutive target values and subtract; `E_{k+1}-E_k=L_lat`.

**Scope:** Any fixed scaled affine layer with `r∤B` and each target-lattice index.  
**Sources:** S04, S06.

### PR-008-026 — Frozen complement strike phase for stride primes

**Classification:** Universal exact conditional phase identity  
**Statement / hypotheses.** Under PR-008-025, when `r|L_lat`, `m_{k+1}≡m_k (mod r)` for every `k`.

**Derivation / evidence.** The recurrence increment `L_lat B^{-e}` vanishes modulo `r`.

**Scope:** Prime stages `r|L_lat` with `r∤B`; base-prime stages use offset locking PR-008-005.  
**Sources:** S04, S06.

### PR-008-027 — Prime-power stride preserves deeper target residues

**Classification:** Universal exact congruence  
**Statement / hypotheses.** If `r^a|L_lat` for a prime `r` and exponent `a>=1`, then `E_k≡A_lat (mod r^a)` for all `k`.

**Derivation / evidence.** The difference `kL_lat` is divisible by `r^a`.

**Scope:** All prime-power divisors of a target stride.  
**Sources:** S05, S06.

### PR-008-028 — Prime-product explicit stride 30030

**Classification:** Explicit exact arithmetic  
**Statement / hypotheses.** The squarefree stride built from primes `2,3,5,7,11,13` equals `30030`.

**Derivation / evidence.** Compute `2310·13=30030`.

**Scope:** The stated six-prime configuration.  
**Sources:** S05, S06, S09.

## 5. Finite machine-validated V4 and bounded V4.1 records

### PR-008-029 — V4 finite one-target source ownership reconciliation

**Classification:** Source-reported finite validated census  
**Statement / hypotheses.** At `E=100000`, `B=30`, exponents `e=1,2,3`, offsets `{11,17,23,29}` and the V4 declared source additions, the reference and segmented engines report `6662` scaled canonical states, `2575` verified prime sources, `1765` obstructed prime sources, `810` prime complements, `2592` owner incidences, and maximum distinct owner depth `4`.

**Derivation / evidence.** The source reports a complete reference-versus-segmented comparison and the integer partition `2575=1765+810`. For owner depth at most 4, `binom(d-1,5)=0`, so the reported `T5-U=0` agrees with the exact depth identity.

**Scope:** The single V4 target and source configuration specified in S04.  
**Sources:** S03, S04.

### PR-008-030 — V4 five-target complete primorial-lattice census

**Classification:** Source-reported finite validated computation  
**Statement / hypotheses.** The five V4 targets `100000,102310,104620,106930,109240` have canonical scaled-state counts `6662,6816,6970,7124,7278`, prime-source counts `2575,2627,2683,2736,2790`, obstructed counts `1765,1702,1869,1825,1927`, and corresponding prime-complement counts `810,925,814,911,863`.

**Derivation / evidence.** The five reported source partitions satisfy `2575=1765+810`, `2627=1702+925`, `2683=1869+814`, `2736=1825+911`, `2790=1927+863`. S04 reports exact reference-versus-segmented agreement for each target.

**Scope:** Five specified V4 lattice targets, `B=30`, exponents 1–3, offsets 11/17/23/29.  
**Sources:** S04.

### PR-008-031 — V4 five-target constant finite affine state increment

**Classification:** Source-reported finite validated identity  
**Statement / hypotheses.** For the four adjacent target steps `E↦E+2310` in the V4 five-target collection, canonical scaled-state count increases by exactly `154`: `6816-6662=6970-6816=7124-6970=7278-7124=154`.

**Derivation / evidence.** Direct subtraction of source-reported counts and agreement with the reported independent affine shell-entry check.

**Scope:** The four adjacent steps in the specified five-target V4 collection.  
**Sources:** S04.

### PR-008-032 — V4 21-target complete reference concordance

**Classification:** Source-reported finite validated computation  
**Statement / hypotheses.** The 21-target V4 segmented sample runs from `E=100000` through `E=146200` in increments of `2310`, using exponents 1–3, base-30 offsets `{11,17,23,29}`, a complete prime ceiling of `382`, and `75` primes in its table. All 21 reference comparisons and all 20 affine boundary-state delta checks are reported passing; every reported adjacent state delta is `154`.

**Derivation / evidence.** The source checkpoint records matching reference results and independently counted exact boundary entries over the declared finite target list.

**Scope:** The specified 21-target V4 source population.  
**Sources:** S04.

### PR-008-033 — V4 first-owner mechanism finite totals

**Classification:** Source-reported finite owner-stage classification  
**Statement / hypotheses.** Across the 21-target V4 sample, `44581` obstructed prime sources are classified as `0` BASE_LOCK, `868` CORE_LOCK, `43648` EXPONENT_ORBIT, and `65` prefix/endpoint events.

**Derivation / evidence.** The recorded mutually distinguished categories sum `0+868+43648+65=44581`.

**Scope:** The 21-target V4 source and first-owner ledger of S04.  
**Sources:** S04.

### PR-008-034 — V4 bounded E≈10^8 source/stage size

**Classification:** Source-reported finite bounded experiment  
**Statement / hypotheses.** For target list `E_k=100000000+2310k`, `0<=k<=9`, four offsets, five exponent layers and `47` owner stage rows through `r<=211`, the run records `10·4·5·47=9400` layer-stage rows.

**Derivation / evidence.** Multiply the declared counts of targets, offsets, exponents and active stage entries.

**Scope:** Specified bounded ten-target V4.1-style sample and stage ceiling `211`.  
**Sources:** S04.

### PR-008-035 — V4 bounded E≈10^8 global stage residual signs

**Classification:** Source-reported finite stage result  
**Statement / hypotheses.** The ten-target, 47-stage bounded run records 470 target-global signed stage residual numerators, each strictly negative, with `0` zero and `0` positive values, after summing the disjoint `(C,e)` layers at fixed `(E,r)`.

**Derivation / evidence.** For each row the source integer residual is `\sum_{C,e}[rN_{r,C,e}-\nu_r(E)C_{r^-,C,e}]`; the finite run reports the sign count `470=470+0+0`.

**Scope:** The 470 measured `(E,r)` pairs with `r<=211` in the source-reported bounded dataset.  
**Sources:** S04.

## 6. Owner-accounting, typed procession and partition results

### PR-008-036 — V4 bounded E≈10^8 fifth-order excess ledger

**Classification:** Source-reported finite owner-depth count  
**Statement / hypotheses.** The ten bounded source target values have fifth-order excess values in target order `299,297,279,172,293,263,309,307,143,195`, calculated using owners `r<=211`.

**Derivation / evidence.** The source records these exact integer values and their owner-stage ceiling. The arithmetic truncation excess for that bounded set is the corresponding sum of binomial owner-depth weights.

**Scope:** Ten declared bounded `10^8` targets and prime-owner ceiling `211`.  
**Sources:** S04.

### PR-008-037 — Fifth-order Bonferroni overlap identity

**Classification:** Universal exact combinatorial identity  
**Statement / hypotheses.** For a finite collection of candidate sources `s`, each with `d(s)` distinct active owners, let `U` be the number with `d(s)>=1`, and let `T5` be inclusion–exclusion truncated after degree 5. Then `T5-U=\sum_{s:d(s)>=1} binom(d(s)-1,5)`, with the binomial convention `binom(n,k)=0` for `n<k`.

**Derivation / evidence.** For each depth `d>=1`, the alternating binomial partial sum equals `1+binom(d-1,5)`; sum over the finite carrier.

**Scope:** Every finite candidate universe with defined, distinct owner sets and exact degree-five intersection counts.  
**Sources:** S03, S04.

### PR-008-038 — Zero-hit stage signed residual identity

**Classification:** Universal exact stage arithmetic  
**Statement / hypotheses.** On any fixed prime-stage survivor universe with pre-stage count `C_{r^-}`, first-owner loss `N_r`, and forbidden-class count `ν_r(E)`, define `\delta_r=rN_r-ν_r(E)C_{r^-}`. For `N_r=0`, `\delta_r=-ν_r(E)C_{r^-}`.

**Derivation / evidence.** Substitute `N_r=0` in the definition; the identity is integer-valued.

**Scope:** Every declared stage ledger with nonnegative integer survivor counts.  
**Sources:** S03, S04, S06.

### PR-008-039 — Physical finite first-owner union identity

**Classification:** Universal exact finite-set identity  
**Statement / hypotheses.** Let `\mathcal B_r` be proper paired obstruction sets on the same finite parity-valid physical radius carrier and `U_{<r}=\cup_{q<r}\mathcal B_q`. Define first-owner set `F_r=\mathcal B_r\setminus U_{<r}` and `N_r=|F_r|`. Then `U_{\le r}=U_{<r}\sqcup F_r`, hence `|U_{\le r}|=|U_{<r}|+N_r`.

**Derivation / evidence.** Elementary disjoint-set decomposition: adding `\mathcal B_r` contributes exactly members absent from prior union.

**Scope:** Every finite physical paired carrier and ordered sequence of proper-owner sets.  
**Sources:** S03, S06.

### PR-008-040 — Source-prime owner incidence/cardinality conservation

**Classification:** Universal exact finite-set identity  
**Statement / hypotheses.** On any finite V4 prime-source carrier `\mathcal K_E`, suppose complete proper-owner certification partitions sources into obstructed complement subset `\mathcal U_E` and prime-complement subset `\mathcal G_E`. Then `K(E)=U(E)+G(E)`.

**Derivation / evidence.** The two disjoint sets exhaust the source-prime carrier by primality/compositeness of complement `c>=2`.

**Scope:** Each V4 source universe with complete owner horizon.  
**Sources:** S03, S04.

### PR-008-041 — Fixed prime stage stage residual as an integer numerator

**Classification:** Universal exact arithmetic  
**Statement / hypotheses.** Let `r` be an odd prime stage, `C_{r^-}` the before-stage survivor cardinality and `N_r` new first-owner losses. The residual is `\mathcal R_r=N_r-(ν_r(E)/r)C_{r^-}` and satisfies `r\mathcal R_r=rN_r-ν_r(E)C_{r^-}∈Z`.

**Derivation / evidence.** Multiply the rational expression by positive integer `r`.

**Scope:** Any declared physical or affine stage universe with locally defined `N_r`, `C_{r^-}`, `ν_r(E)`.  
**Sources:** S03, S04, S06.

### PR-008-042 — Typed arithmetic procession state construction

**Classification:** Universal set-theoretic construction  
**Statement / hypotheses.** For each label `α`, let `I_α,S_α` be sets/types and `P_α:I_α→S_α` a function. Its tagged graph is `G_α={(α,x,P_α(x)):x∈I_α}`. The disjoint union `\mathscr B=\bigsqcup_α G_α` retains both state identity `α` and each index `x`.

**Derivation / evidence.** By construction, tagging identifies the originating map and the index/state record, and preserves fibers in the disjoint union.

**Scope:** Every declared family of typed arithmetic state maps.  
**Sources:** S02.

### PR-008-043 — Typed multi-procession compatibility signature

**Classification:** Universal exact product-of-maps construction  
**Statement / hypotheses.** Given a common index set `B_C`, maps `π_i:B_C→I_i`, and typed processions `P_i:I_i→S_i`, define `Σ_C(b)=(P_i(π_i(b)))_{i∈C}`. Each component recovers its named procession state at the selected index.

**Derivation / evidence.** Function composition produces each coordinate. The heterogeneous product retains the distinct state-space types.

**Scope:** Every family of compatible indexing projections with defined state maps.  
**Sources:** S02.

### PR-008-044 — Typed relation layer over procession bundle

**Classification:** Universal exact set-theoretic construction  
**Statement / hypotheses.** For a typed procession-state bundle `\mathscr B`, any relation label `λ` with arity `k_λ` defines an embedded relation `R_λ⊆\mathscr B^{k_λ}`. The collection `(\mathscr B,(R_λ)_λ)` is a well-defined many-sorted relational structure; the 5iBER description uses this construction.

**Derivation / evidence.** Each relation is a subset of a Cartesian product of the indexed state bundle; compatibility follows from explicit typing and the declared arity.

**Scope:** Any family of typed arithmetic processions with declared relations.  
**Sources:** S02.

### PR-008-045 — Partition complementary-anchor symmetry

**Classification:** Universal exact rational arithmetic  
**Statement / hypotheses.** For even target `E` and rational fracture `ρ`, define `a_ρ=(1/2-ρ)E` and `b_ρ=(1/2+ρ)E`. Then `a_ρ+b_ρ=E`. For every integer `s` and complementary integer `E-s`, `(s-a_ρ)+((E-s)-b_ρ)=0`.

**Derivation / evidence.** Add the centers to obtain `E`, then substitute the complementary pair.

**Scope:** All rational fractures producing the declared anchor coordinates; prime-source distances use exact rational arithmetic.  
**Sources:** S01.

### PR-008-046 — Equal fraction parameters produce equal partition centers

**Classification:** Universal exact rational identity  
**Statement / hypotheses.** If rational `ρ_1=ρ_2`, then both partition anchor center functions `(1/2∓ρ_i)E` coincide for every target `E`. In particular, `ρ=2/5` and `ρ=4/10` define the same centers.

**Derivation / evidence.** Equality of reduced rational values is preserved by addition and multiplication by `E`.

**Scope:** Every target integer and equal fracture ratios.  
**Sources:** S01.

### PR-008-047 — Exact binary scale shell reconstruction

**Classification:** Universal exact integer arithmetic  
**Statement / hypotheses.** For positive integer `E`, let `j=E.bit_length()-1=floor(log_2 E)` and `z=E-2^j`. Then `E=2^j+z` with `0<=z<2^j`.

**Derivation / evidence.** Bit length locates the unique binary scale interval `2^j<=E<2^{j+1}`.

**Scope:** All positive integer targets.  
**Sources:** S01.

### PR-008-048 — Finite v2 E=100000 and E=1000000 baseline reports

**Classification:** Source-reported finite scanner counts  
**Statement / hypotheses.** At `B=30`, selected exponents `e=1,2,3`, offsets `{11,17,23,29}`, and the declared finite affine coefficient coverage, the two v2 completed runs report: `E=100000`: `6662` scaled states, `313114` residue rows, `2475` OMC rows; `E=1000000`: `8796` scaled states, `413412` residue rows, `3217` OMC rows; `108/108` completed chunks in each.

**Derivation / evidence.** S03 and S06 preserve the counts and confirm the second run reused all 108 finished chunks when restarted with the identical configuration.

**Scope:** The two specifically described bounded v2 affine sample runs.  
**Sources:** S03, S05, S06.

### PR-008-049 — Stagewise exact finite inclusion–exclusion inequality

**Classification:** Universal finite-set Bonferroni inequality  
**Statement / hypotheses.** For a finite carrier `X` and obstruction events `(A_i)` on `X`, define `T_t` by inclusion–exclusion intersections of order at most `t`. For even `t=4` and odd `t=5`, `T_4<=|\cup_i A_i|<=T_5`. At a stage `r`, the new first-owner count satisfies `N_r+T_{4,<r}<=T_{5,<=r}`.

**Derivation / evidence.** The first claim is the even/odd Bonferroni bound. The second combines `N_r=|U_{\le r}|-|U_{<r}|`, an upper bound on `|U_{\le r}|` by `T_{5,\le r}`, and a lower bound on `|U_{<r}|` by `T_{4,<r}`.

**Scope:** Any single finite carrier with complete identified event family and first-owner staging.  
**Sources:** S03, S06.

## 7. Source-bounded validation ledger

The V4 counts refer to the verified **affine source-prime** universe with the stated base, exponents, offsets and proper-endpoint additions. The complete V4 reference-versus-segmented comparisons cover one, five and twenty-one low-scale targets, respectively. The `E≈10^8` outputs refer to the explicit low-prime stage ceiling `r<=211` and ten selected targets. The v3.1 Runs 7–10 JSON/Markdown files specify target schedules and computational estimates; exact lattice phase formulas above apply to those schedules independently of run execution.

**Reported Lean artifacts:** S03/S06 identify `PartitionMidpointBridge.lean`, `PairedFirstOwnerBridge.lean` and `LPFPhysicalOwnerUnion.lean` as locally compiled in the referenced FiberSpace checkpoint. The exact finite-set first-owner conservation theorem is stated as PR-008-036. The compilation evidence is a source-reported checkpoint status; declaration signatures remain available through the cited source chain.

**Result count:** 49 numbered statements.  
**Source register:** 12 files, each with unique Drive identity.  
**Variable controls:** `M_mid` (Goldbach midpoint), `m` (affine coefficient), `A_lat` (target lattice anchor), `B` (affine base), `C` (base residue), `e` (source exponent), `r` (prime stage), `N_r` (first-owner loss), `
u_r(E)` (number of forbidden raw classes), and `d_E(s)` (distinct owner depth) are separately defined.

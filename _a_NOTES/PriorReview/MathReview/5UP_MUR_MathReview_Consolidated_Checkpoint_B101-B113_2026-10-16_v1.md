# 5UP–MUR–Space — Consolidated MathReview Checkpoint and Continuation Outline

**Checkpoint:** `MATHREVIEW-B101-B113-20261016-V1`  
**Research scope:** Batches 101–113, current source comparisons, latest V71 LedgerLog review, and the planned Batch 114 proof step.  
**Data custody:** additive checkpoint; original batch archives, project records and Lean sources are preserved.  
**Primary purpose:** one restartable map of established arithmetic, bounded certificates, formal host acceptance and global closure goals.  

## 1. Goals, current stage, and operating contract

- **Primary goal:** determine strong Goldbach for every even integer `E≥4`, through a complete universal proof or an explicitly certified counterexample.
- **Working positive-capacity route:** prove a strictly positive surviving Goldbach-pair count for every sufficiently large even target and verify the finite complement.
- **Current math checkpoint:** Batch 113 completed and source-audited; **next step: Batch 114 — Uniform Signed-Phase Remainder and External Collision Lower Bounds**.
- **Current host stage:** V70 installed receiving baseline; V71 C8 accepted as an isolated staged theorem set; V71 C9 source prepared for compilation.
- **Resource/custody contract:** ≤570 seconds per bounded run; target <8 GiB RAM (Lean host 7.5 GiB PSS, 1 GiB reserve, two threads); independent direct/CRT verification; 50 numbered findings per new batch; no edits to archived research; checkpoint in MathReview after substantive mathematics.

## 2. Common domain and the exact capacity spine

For even `E≥6`, set `z=ceil(E^(1/3))`, `H=floor(sqrt(E−3))`, `Q={q prime:z<q≤H}` and the physical half-carrier `A_E={odd a:z<a≤E/2}`, with `b=E−a`. At cutoff `c≤z`, retain pairs whose endpoints avoid every prime `≤c`. Let `h(a)` count **distinct proper** tail-prime hits on both endpoints, `F_{j,c}=Σ_{a∈S_c} binom(h(a),j)`, `L₂=|S_z|−F_{1,z}+F_{2,z}`, and `C_z=F_{3,z}−F_{4,z}`. `G(E)` counts prime/prime pairs in this restricted carrier; `E=4` has the separate base witness `2+2`.

**Exact identity, all admissible even targets:**

```text
G(E) = L₂(E) − C_z(E)
K(E) = N_(2,1)^square(E) + 3 N_(2,2)(E)
C_z(E) ≤ K(E) + D(E;u,w)
```

Here `D` counts unique occupied mirrored physical owner fibers rather than raw triple descriptions. The latter bound is conditioned on the precisely retained Batch 109–113 sieve and exceptional-phase predicates.

## 3. Thirteen-batch discovery timeline

| Batch | Arithmetic advance | Source-audited finite scope |
|---|---|---|
| [B101](https://drive.google.com/file/d/1WuzAXmjv5aIGk4RRwslEdUpLgmozwM_u/view) | C_c=F_{3,c}-F_{4,c}; G>=L2-C_c; adaptive cutoff failures/successes exposed | 11,705 inherited targets; 1,241 improved first cutoffs; 61 2–20M and 21 20–80M stress targets |
| [B102](https://drive.google.com/file/d/1md-4_HShcn7YyYdTPRJCQ57KejujdE9m/view) | Unique external-root multiplier in short prefix; weighted excess and resonance taxonomy | 27 targets; 270 cutoff rows; 271,795,948 physical visits |
| [B103](https://drive.google.com/file/d/1D12Px7Ks2XKra2SGkuYthobmUEtp0Yjw/view) | E=mA+nB (A=qr,B=st); gcd compatibility and unique-root or diagonal handling | 30 heldout targets; 300 cutoff rows; 25 CRT rows and 20 paired-F4 rows |
| [B104](https://drive.google.com/file/d/1EzU_POhwuFXAiFbU_l3YkqmVivxKX1fQ/view) | Placement-sensitive U104>=F3,c with cutoff/local endpoint capacities; complete-sieve species splitting | 998 consecutive even E=6..2000, plus three large targets; independently cross-audited |
| [B105](https://drive.google.com/file/d/1EoMELhf0nWv-19dyIOFmSxrGJ1wCCuJo/view) | Long t<z²; small-prime sieve at z tests t primality; exact CRT small-wheel class product | 501 even targets at w=3; 2,495 independent scalar field matches; 192 CRT periods |
| [B106](https://drive.google.com/file/d/1cO79MXZlT6C_NT8xUdLBfvx2wx6uChax/view) | V106(E,w) uses prime multipliers; exact residue-class discrepancy identity | 504 targets; 2,782 cutoff rows; 14,577 applicable phase records |
| [B107](https://drive.google.com/file/d/1FRHqHBDENMJ0gNfbdZb7-0U73JuY_U7_/view) | Distinct sieve depths (u for multiplier, w for cofactor), with exact terminal recovery | 504 targets; 11,644 cutoff matches; 738 CRT-period checks |
| [B108](https://drive.google.com/file/d/12ZFq7Av_g4Jlc37Z9JGrkM-W39HrqTQG/view) | Prime-supported resonant terms, |{s in Q:s|E}|<=2, sharper capacity | 504 inherited targets; zero-wheel positive margins 497/504 |
| [B109](https://drive.google.com/file/d/1W6al-rIW7FUD86ai0O9QueAuESN9slXO/view) | Odd root modulo 2s; owner descriptions projected to unique physical mirrored pair | 512 targets; 11,868 cutoff matches; 13,760 CRT floor checks |
| [B110](https://drive.google.com/file/d/1NNfVxIP9dRTx0ea_tqdRHCr9SLij7hCn/view) | Fiber multiplicities {0,1,2,4}; D=A1-A2+3N4; quadratic collision ceiling | 512 targets; 4,059 cutoff rows; 44,649 field matches |
| [B111](https://drive.google.com/file/d/1USFhPgNCIk6zr8CaTpeXfSWD0KnisnYN/view) | A2=CS+CT+CX+2N4; D=A1-CS-CT-CX+N4; directional N4 ceilings | 512 targets; 4,059 cutoff rows; 101,475 compared fields |
| [B112](https://drive.google.com/file/d/1JB_J9IAN85IgGwWSDuUdPanI8_nka3fV/view) | u_dagger=floor(H/min(Q)); at u>=u_dagger, CT=CX=N4=0 and D=A1-CS | 2,995 qualifying inherited cutoff rows; 1,024 w=z rows; 105 fresh cutoff settings |
| [B113](https://drive.google.com/file/d/11HoYhYWYN6UwhatKa9ql0M0DFV27yqE7/view) | CS=CS_ext+CS_res; D=A1-CS_ext-CS_res; signed physical-prefix floor phase remainder | 8 cutoff rows on 7 selected large targets; 21 independent fiber checks; 300 CRT period checks |

These are separate *evidence classes*: universal arithmetic identities and conditional implications apply to their stated infinite domains; finite audits apply to the explicitly tested targets/cutoffs; batch Lean handoffs are specifications until a matched host compile/axiom receipt is accepted.

## 4. Latest exact collision reduction (Batches 110–113)

- **TC-01 · B101** — `G(E)=L2(E)-C_z(E)`. *Domain/status:* universal arithmetic identity under the physical carrier definitions.
- **TC-02 · B109** — `C_z(E)<=K(E)+D(E;u,w)`. *Domain/status:* universal arithmetic owner-envelope inequality with inherited owner-triple guards.
- **TC-03 · B110** — `m(x) in {0,1,2,4}; D=A1-A2+3*N4`. *Domain/status:* universal arithmetic physical-fiber spectrum.
- **TC-04 · B111** — `A2=CS+CT+CX+2*N4; D=A1-CS-CT-CX+N4`. *Domain/status:* universal arithmetic physical edge decomposition.
- **TC-05 · B112** — `u>=u_dagger => CT=CX=N4=0 and D=A1-CS`. *Domain/status:* universal arithmetic when Q nonempty and cutoffs admissible.
- **TC-06 · B113** — `D=A1-CS_ext-CS_res <= A1-CS_ext`. *Domain/status:* universal arithmetic under TC-05; retained resonance guards.
- **TC-07 · B113** — `L2>K+A1-CS_ext ==> G>0`. *Domain/status:* universal conditional under TC-05; E even >=6.
- **TC-08 · B113** — `N_(q,s)=kappa*floor(ell/M)+delta_(q,s), 0<=delta<=kappa`. *Domain/status:* generic CRT root with physical interval floors, empty interval treated separately.

The constructive multiplier cutoff is `u†=floor(H/min Q)` for nonempty `Q`. At `u≥u†`, shared-long (`CT`), opposite-orientation (`CX`) and four-owner (`N4`) contributions vanish. The residual shared-short collisions partition into external (`CS_ext`) and shared-prime resonant (`CS_res`) categories. The long-cofactor owner prime support, proper incidence, prime-self masks, physical interval and parity restrictions are preserved.

**Current exact external-only implication:**

```text
E even >=6, Q nonempty, u_dagger<=u<=z, 0<=w<=z
and L₂(E) > K(E) + A₁(E;u,w) − CS_ext(E;u,w)
   ==> G(E)>0.
```

**External CRT root:** for long primes `s1<s2` and a distinct short prime `q`, `n ≡ E·(s1 s2)^(-1) (mod q)` with `0<n<z<q` has at most one physical multiplier. Shared-prime cases require `q|E` and are counted separately. **Signed floor:** generic odd CRT owner prefixes have `N=kappa·floor(ell/M)+delta`, `0≤delta≤kappa`, with empty intervals assigned zero. The future quantitative bound must control actual phase remainders `delta` across columns.

## 5. Finite arithmetic checkpoint (Batch 113)

| Even E | u | w | L₂ | K | A₁ | External credit | Resonant credit | D | External-only margin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10000 | 4 | 0 | 139 | 0 | 54 | 3 | 0 | 51 | 88 |
| 100000 | 5 | 0 | 913 | 18 | 486 | 63 | 0 | 423 | 472 |
| 1000000 | 9 | 0 | 6328 | 132 | 5122 | 829 | 0 | 4293 | 1903 |
| 2000000 | 11 | 0 | 11248 | 154 | 9421 | 1595 | 0 | 7826 | 3268 |
| 5000000 | 12 | 0 | 24457 | 296 | 22727 | 4010 | 0 | 18717 | 5444 |
| 10000000 | 14 | 0 | 44643 | 567 | 41205 | 7289 | 0 | 33916 | 10160 |
| 56000002 | 19 | 0 | 150480 | 1647 | 197303 | 35413 | 335 | 161555 | -13057 |
| 56000002 | 29 | 0 | 150480 | 1647 | 180849 | 32395 | 335 | 148119 | 379 |

The eight selected cutoff rows cover seven large even targets. The `E=56,000,002` rows demonstrate why *structural collapse* (`u=19`) and *strict positive margin* (`u=29`) are distinct milestones. At `(u,w)=(29,0)`, the external-only margin is `+379`, while including `335` resonance credits gives exact physical margin `+714`. Batch 113 also records 21 independently reconciled physical-fiber cases and 300 CRT period-phase checks. See [Batch 113 reproducibility ZIP](https://drive.google.com/file/d/1JSrqxjcIjJcfu7O5MoHsQb0F8RayDtDW/view).

## 6. Live LedgerLog and Lean integration (latest reviewed)

- **V70** remains the reported installed receiving baseline (`547` registered libraries; `292` default targets).
- **V71 C7**: isolated host-accepted stage; `113/113` core axiom reports and four consumer reports; `installed=false`.
- **V71 C8**: later isolated host-accepted stage; `137/137` core reports, four consumer reports, 13 source hashes, `installed=false`. [Acceptance and C9 plan](https://drive.google.com/file/d/1OpvosahYgk2nJv6pGebMrLdWIzPjBqcA/view).
- **V71 C9**: even-target countercase bridge **source prepared / awaiting host compilation**; 14 proposed exports, planned 151 cumulative core reports and four consumer reports. [Source handoff](https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view).
- **Batch 113 Lean handoff**: 24 staged theorem targets for cofactor owner roots, signed CRT physical prefixes, and strict-margin consumer; host integration remains a distinct audit gate.

A core distinction: host-accepted finite-set and arithmetic bridge lemmas may be reused as interfaces; the **all-even strict positive capacity inequality remains an explicit mathematical proof objective**. Native physical masks, resonance, canonical cubic frontier, exact PrimeEX profiles, C7 cofactor intervals and C8 countercase APIs must be preserved. The 56 original proposal items plus six bridge additions and their dependencies are frozen in the upstream V71 register.

## 7. Open proof gates and Batch 114 sequence

1. **LedgerLog and native source reconciliation** (`NEXT`): Review newest C9 receipts and accepted C8 definitions before reusing native cofactor cells.
2. **Signed CRT phase-sum bound** (`OPEN ANALYTIC`): Derive an explicit upper envelope on summed actual short-prefix remainders delta(q,s); retain endpoint floors, parity, sieve and resonance.
3. **External collision-credit lower bound** (`OPEN ANALYTIC`): Construct independently proved C_S^ext lower bound using matched double-long CRT roots (not inferred from mean density).
4. **Carrier lower bound** (`OPEN ANALYTIC`): Produce target-uniform L_min(E)<=L2(E), aligned with V71 cofactor intervals and native physical carrier.
5. **Constructive strict-margin threshold** (`GLOBAL CLOSURE TARGET`): Exhibit explicit u(E), w(E), E0 with a proof L_min(E)>U_max(E) for all even E>=E0.
6. **Finite complement** (`DEPENDS ON E0`): Certify every even 4<=E<E0 by an independently checked exact finite method, including E=4, edge and diagonal cases.
7. **Formal integration** (`HOST STAGING`): Lean proof/consumer/axiom audits in pinned host; retain native predicates, original A0-A7 catalog and source hashes.

The decisive global acceptance criterion is a proved explicit `E₀`, target-only `u(E),w(E)` and proved bounds `L_min(E)≤L₂(E)`, `U_max(E)≥K(E)+D(E;u,w)` satisfying `L_min(E)>U_max(E)` for all even `E≥E₀`, followed by exhaustive independently certified `4≤E<E₀`. An alternative path is a rigorously demonstrated counterexample. The next step is analytic rather than another unbounded target census.

## 8. Resumption and source custody

**Resume order:** read the newest `LedgerLog/2026-10-16` (or later daily folder), then this consolidation and the Batch 113 report/ZIP; verify the current V71 acceptance receipt; derive and test Batch 114 bounds; write source-hashed findings and a new MathReview checkpoint. All original source files and historical status in frozen registers remain intact.

**Ledger review sources:**
- [L-C7 · V71 C7 accepted](https://drive.google.com/file/d/1Qq7jWDL79pceOYcJ1Wx6xfKUrt06IHW-/view)
- [L-C8 · V71 C8 acceptance and C9 plan](https://drive.google.com/file/d/1OpvosahYgk2nJv6pGebMrLdWIzPjBqcA/view)
- [L-C9 · V71 C9 handoff](https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view)
- [L-C9registry · V71 C9 theorem/path registry](https://drive.google.com/file/d/1B2WrFtCzUhQVc-IYuEDbMJkrrGlou_Vb/view)
- [L-LL2 · LedgerLog2 coverage audit](https://drive.google.com/file/d/1p7bR-4iq4tKMSgtrstDP2SqboBkMQ66J/view)

**Batches 105–113 local report SHA-256 manifest:**

| Batch | Local source report | SHA-256 |
|---|---|---|
| B102 | `Batch_102_Verified_Arithmetic.md` | `fc7bf92be31fcb69172a51ea04a810885feca9c0399e5e6df3bad740de5d6ae7` |
| B103 | `Batch_103_Affirmative_Verified_Arithmetic_v2.md` | `5cca2de047fecac9d3599574a32b62ec661d27b2c601a305a7f804f29b3a9c03` |
| B104 | `Batch_104_Affirmative_Verified_Arithmetic.md` | `3f5203ed125144c6a04fdde62c59decd0a4283a2169ea42c919380857116a669` |
| B105 | `Batch_105_Affirmative_Verified_Arithmetic.md` | `e301d43f7737aeaa8526e6ea8fd4249800ab598ca123c73d7f0bb8312edd54c0` |
| B106 | `Batch_106_Affirmative_Verified_Arithmetic.md` | `19503e0a8a4b22c7141c6a517dec1051ea9066c0a2e0d112f6e17632626e4ac7` |
| B107 | `Batch_107_Affirmative_Verified_Arithmetic.md` | `54104ced98fd8f8417f50c284b185c26312906e77066debad405ac4bbbe4975d` |
| B108 | `Batch_108_Affirmative_Verified_Arithmetic.md` | `b6248e8d47e859c0b4168392b173f62aaa4f266bfe5ff58ee3dcdfa441382123` |
| B109 | `Batch_109_Affirmative_Verified_Arithmetic.md` | `2f9959a7953fddd5ef97cdc7b3a5e86b07cd7ed26249050abae94b1043a54e47` |
| B110 | `Batch_110_Affirmative_Verified_Arithmetic.md` | `3648f424ecc8abed790236bd558d2d0a0119db34b8d47e305f9c219ee8a9ac82` |
| B111 | `Batch_111_Affirmative_Verified_Arithmetic.md` | `e269433c28d6436fb41e2e6ac60f4c635bce50a2cb472442964b281379c8ca94` |
| B112 | `Batch_112_Affirmative_Verified_Arithmetic.md` | `406a9810b8b1341acae615b713be08b2270d67a5ffb20604bcf1cbe6aecf60ab` |
| B113 | `Batch_113_Affirmative_Verified_Arithmetic.md` | `76a0ef6892406dd18c6d45856e53d1fda26b4f36ca3bb545812394e170eee312` |

**Associated JSON:** `5UP_MUR_MathReview_Consolidated_Checkpoint_B101-B113_2026-10-16_v1.json` (matching batch IDs, theorem-chain IDs, finite case fields, source links, ledger states, and open proof gates). The JSON contains descriptive records; results and proof classifications remain tied to their primary linked sources.


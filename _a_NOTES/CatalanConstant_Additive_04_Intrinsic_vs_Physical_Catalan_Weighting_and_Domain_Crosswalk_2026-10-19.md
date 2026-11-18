# CatalanConstant — Additive Compatibility Note 04/05
## Intrinsic-versus-Physical Catalan Weighting and Domain Crosswalk

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Status:** `ADDITIVE_COMPATIBILITY_NOTE / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Companions:** `CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md`; `CatalanConstant_Additive_02_SQ_C_Source_Relations_and_Construction_History_2026-10-19.md`; `CatalanConstant_Additive_03_Count_Semantics_and_LPF_GPF_Ownership_Dictionary_2026-10-19.md`.  
**Authority:** The five Director-confirmed CatalanRefocus guidance documents are canonical in the Catalan project and this chat; project-wide 5UP adoption awaits external review.  
**Change policy:** Source formulas, receipts, fractions, sign enclosures, window coordinates, native arithmetic, original files, and theorem identifiers are **preserved unchanged**. This is a companion interpretation/reference document and includes no new research execution.

## 1. Purpose and governing distinction

The Catalan investigations share prime-indexed Exact Species, LPF/GPF coordinates, signed modulo-4 characters and native Wave/Prefix/Shear placements, but they apply those coordinates to **different carriers** with **different weights**. The same label `(LPF, GPF, species)` can group several mathematical measures without identifying their summands.

In particular:

1. **Intrinsic signed Euler/Dirichlet arithmetic** weights a canonical odd integer `N` by `χ₄(N)/N²`, with one term per integer in a declared arithmetic shell.
2. **Construction-history arithmetic** optionally weights the **same** integer by `m(N)χ₄(N)/N²`, under the CatalanRefocus B05 accepted unordered square-block / one-cube grammar. Its extra-history component is `(m(N)−1)χ₄(N)/N²`.
3. **Physical paired +2 arithmetic** weights the selected *pair position* `x` by `B(x) = 4(x+1)χ₄(x)/(x²(x+2)²)`. Native physical events are assigned to a selected composite endpoint and first-owner/species class under the historical run's rule; their weight remains evaluated at the original physical pair coordinate `x`.
4. **Factorial-anchored physical Catalan arithmetic** (CatalanRefocus B02–B04) selects actual integers `N=m!+s` in an explicit first-owner interval and sums `χ₄(N)/N²`, with a separate `Q=rW` cofactor anti-period pairing. These events have their **own finite population**, distinct from the CC/CF plus-two pair census.

**Principle:** A common source-exponent classification licenses a shared *grouping axis*. Equality, comparison or transport of weighted sums additionally requires an explicit population, member/pair map, endpoint role and weight definition. The native physical first-owner assignment remains governed by the original research implementation and mathematical conditions.

## 2. Source domains and universal Catalan identities

For positive odd `N`, the Dirichlet character modulo four is `χ₄(N)=+1` for `N≡1 (mod 4)` and `χ₄(N)=−1` for `N≡3 (mod 4)`; for even `N`, `χ₄(N)=0`. The multiplicative unit `N=1` contributes `+1` to the Dirichlet series, while `0` is the additive/modular zero anchor outside reciprocal-square weights.

For `Re(s)>1`, absolute convergence gives the exact series and Euler product

\[
\beta(s)=\sum_{N\ge1}\frac{\chi_4(N)}{N^s}
=\prod_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1},
\qquad G=\beta(2).
\]

For a finite odd-prime alphabet `P`, define `z_p=χ₄(p)/p²` and the unique-integer factor `U_p(z_p)=1/(1−z_p)`. For a prescribed canonical species pattern `σ` and exact odd-prime owners `(r,g)` within that finite alphabet, the **intrinsic rational coefficient** is the signed sum over its corresponding `P`-smooth canonical integers:

\[
F_{P;r,g,\sigma}
=\sum_{\substack{N>1\ \mathrm{odd},\ \operatorname{Supp}(N)\subseteq P\\
\operatorname{LPF}(N)=r,\ \operatorname{GPF}(N)=g,\ \sigma(N)=\sigma}}
\frac{\chi_4(N)}{N^2}.
\]

The permitted local exponent states are the exact five CC-07 classes, including their geometric infinite-depth tails. `F` is rational for the **finite prime-source alphabet** and a supported finite-state signature; the underlying exponent depths may be unlimited. The historically recorded `full`, `depth4`, and `tail=full−depth4` are separate exact rational fields under the original SE definition and source version. No new interpretation of the depth-four truncation is introduced here.

For an unrestricted odd integer set `F⊆{1,3,5,…}`, the ordinary signed and unsigned intrinsic measures are, respectively,

\[
C(F)=\sum_{N\in F}\frac{\chi_4(N)}{N^2},\qquad
C^+(F)=\sum_{N\in F}\frac{1}{N^2}.
\]

They converge absolutely when `F` is any subset of the positive odd integers. For a finite `F`, they are exact rational numbers. The signed integer-character count `\sum_{N∈F} χ₄(N)` is another distinct statistic, having no reciprocal-square denominator.

### 2.1 Owner-shell Euler factors

At `s=2`, with `U_p=1/(1−χ₄(p)/p²)`, the intrinsic exact LPF and joint LPF–GPF shell identities (for odd primes) are

\[
L_r^{U}=(U_r-1)\prod_{q>r}U_q,
\]

\[
J_{r,g}^{U}=(U_r-1)(U_g-1)\prod_{r<q<g}U_q\quad(r<g),
\qquad J_{r,r}^{U}=U_r-1.
\]

The LPF first-composite shell subtracts the singleton prime term `z_r=χ₄(r)/r²`, as recorded in CatalanRefocus D5. For each fixed joint `(r,g)` shell, the prime alphabet is finite even though exponent depth is infinite; for fixed LPF `r`, larger prime cofactors are unbounded and the product converges absolutely. A physical sieve population remains a separately selected subset of the corresponding integer shell.

## 3. The independent construction-history measure

Let `N=∏_p p^{e_p}` and let `b(e)` be the canonical square-block depth: `b(0)=b(1)=b(3)=0`, `b(2k)=k (k≥1)`, and `b(2k+3)=k (k≥1)`. Under the canonical one-cube-correction and unordered square-block grouping grammar,

\[
m(N)=\prod_{p\mid N}\operatorname{part}(b(e_p)),\qquad m(1)=1.
\]

The path-weighted and extra-history signed observables on a specified odd integer population `F` are

\[
C^{\rm paths}(F)=\sum_{N\in F}m(N)\frac{\chi_4(N)}{N^2},
\qquad
\Delta(F)=\sum_{N\in F}(m(N)-1)\frac{\chi_4(N)}{N^2}.
\]

`C^{paths}(F)=C(F)+Δ(F)` by termwise addition. A **source-incidence** marker independently records which actual primes have local history multiplicity above one; it assigns one canonical occurrence per exponent vector, rather than multiplying by `m(N)`.

The CatalanRefocus local history-weighted factor is

\[
V_p(z)=z+(1+z^3)\operatorname{Part}(z^2),\quad
\operatorname{Part}(t)=\prod_{j\ge1}(1-t^j)^{-1},
\]

and the source-incidence split is `U_p=W_p+A_p`, with `W_p=1+z+z²+z³+z⁵` and `A_p=z⁴+z⁶/(1−z)`. The factors `V_p`, `W_p` and `A_p` answer **different** multiplicity questions. The D5/D6 owner-shell products apply to the same source-indexed canonical integer populations as the ordinary `U_p` products, but with these separate weights/markers.

**Guard:** An accepted CC-07/SE-02 intrinsic `F_{P;r,g,σ}` coefficient remains a **unique-integer Euler coefficient**. History-weighting defines another observable with its own identifier, selection and certificate; it is never silently substituted for the accepted original fraction.

## 4. Physical +2 pair weight: the index is `x`

For **odd** `x≥1`, `χ₄(x+2)=−χ₄(x)`. Consequently the two-endpoint pair identity is universally exact:

\[
\begin{aligned}
B(x)&=\frac{\chi_4(x)}{x^2}+\frac{\chi_4(x+2)}{(x+2)^2}\\
&=\chi_4(x)\left(\frac1{x^2}-\frac1{(x+2)^2}\right)
=\boxed{\frac{4(x+1)\chi_4(x)}{x^2(x+2)^2}}.
\end{aligned}
\]

Its **sign** is `χ₄(x)`, and its absolute magnitude equals `4(x+1)/(x²(x+2)²)`. The identity concerns the signed sum of the odd pair terms, independently of whether either endpoint is prime or composite. The *physical event selection* in CF/CC separately asks which pair positions are included and how they are assigned to a composite first owner.

For an accepted physical event `o`, retain the historical native data (where stored):

- Run, Wave, window, host/Prefix/Shear location and any mirrored-side/endpoint-role information;
- Original odd pair coordinate `x(o)` and its physical pair `(x(o),x(o)+2)`;
- Selected composite endpoint `e(o)`, its prime-exponent/species description and LPF first-composite owner, GPF and source relationships;
- Original native event identity and occurrence frequency/aggregation unit.

Then its original weighted contribution is `w_physical(o)=B(x(o))` under the run's accepted event-weighting convention. In particular, **substituting `e(o)` or a source root `N` for `x(o)` in this formula changes the observable**. Repeated physical occurrences of the same canonical endpoint (across distinct windows or roles) retain the original event multiplicity.

A selected physical cohort `O_{r,g,σ}` can be *described* by the owner/species labels of `e(o)`, and its physical signed mass is

\[
S^{\rm pair}(O_{r,g,\sigma})=\sum_{o\in O_{r,g,\sigma}} B(x(o))
\]

when each original event contributes once in the cohort. If a historical row stores compressed occurrence counts, use the archived per-row signed mass/positive-negative channels and its exact frequency instead of treating one grouped row as one event. The equality above is the expanded mathematical description of the same event selection; source tables remain authoritative for their native aggregation convention.

### 4.1 Historical exact scaled signed mass

The accepted CC/SE physical source preserves nonnegative positive and negative mass enclosures at integer scale `10^48`. If `P_L≤P≤P_U` and `N_L≤N≤N_U` are the original **scaled** positive/negative bounds for one physical cohort, its signed mass is enclosed by

\[
\boxed{\frac{P_L-N_U}{10^{48}}\le S^{\rm pair}\le\frac{P_U-N_L}{10^{48}}}.
\]

The recorded integer endpoints, scale, Wave breakdown, and source identifiers supply the finite certificate. A decimal midpoint is a **presentation approximation to the stored interval**, rather than a replacement for the exact enclosure or an independent rational Euler coefficient. Physical sign conclusions are drawn from the actual interval endpoints, not from rounding or cancellation of displayed decimals.

### 4.2 Same owner labels, independent weighted totals

For `(r,g,σ)`, define separately:

- `Intrinsic(r,g,σ;P)`: one term `χ₄(N)/N²` for each canonical integer in the stated finite-alphabet Euler shell.
- `Physical(r,g,σ;O)`: original `B(x)` over selected physical **occurrences**, using selected endpoint species/owners and the original native Wave/window criteria.
- `Paths(r,g,σ;F)`: `m(N)χ₄(N)/N²` over a stated integer population (including a physically selected integer set only when that set is defined and deduplicated as intended).

The matching `(r,g,σ)` key is an **index alignment**. Each total retains its own unit, domain, multiplicity and denominator. Comparing their values or signs creates a comparison statistic; any deeper correspondence requires a separately stated theorem or experiment. This prevents a projection between owner keys from being mistaken for an equality of the underlying masses.

## 5. Factorial-anchor CatalanRefocus is a fourth, distinct physical selection

CatalanRefocus B02 selects the factorial-anchored interval

\[
B=10!=3{,}628{,}800,\quad W=210,\quad r=11,\quad I=(B,B+2{,}000{,}000].
\]

Its first-composite-owner population is exactly the integers

\[
F_{11}(I)=\{N=B+s\in I:\ 11\mid N,\ \gcd(s,210)=1,\ N\ge11^2\}.
\]

The historically accepted **41,559 distinct integers** carry the signed weight `χ₄(N)/N²`. The B02 exact-rational aggregate is approximately `−7.593742563676762×10⁻¹⁴`. Its B05 D3 extension retains the same 41,559 canonical integer terms and, as an independent statistic, 41,588 construction histories (29 extras); its signed history surplus is approximately `−3.1197755480×10⁻¹⁴`. These values are within the specified **finite factorial-anchor** domain and are not CC/SE physical `+2` window values.

For the B03 signed cofactor-orbit construction, `Q=rW=2310≡2 (mod 4)` and `a` an eligible odd cofactor, the exact anti-period property is

\[
\chi_4(a+Q)=-\chi_4(a).
\]

When `r^e a` and `r^e(a+Q)` both lie in the prescribed owner-exponent population, their signed reciprocal-square pair is

\[
\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).
\]

This is a `Q`-spaced **cofactor pair in a factorial-anchored run**, whereas `B(x)` is the `+2`-spaced **physical pair coordinate** in the CC/CF research. The two identities use related mod-four character arithmetic but refer to different indexed objects and different selections. CatalanRefocus B03's recorded 20,235 opposite-character pairs and 1,089 unpaired positions belong to its own accepted 41,559-integer cohort.

## 6. Historical carrier-and-weight comparison table

| Study / source family | Underlying selected carrier | Arithmetic weight or recorded measurement | Selection and provenance condition | Accepted scope |
|---|---|---|---|---|
| Dirichlet beta / Catalan | Odd integers `N≥1`, unit included | `χ₄(N)/N²` once per `N` | Infinite canonical integer support | Universal exact series (absolute convergence) |
| CC-06 / CC-07 / SE-02 intrinsic Euler | Odd `P`-smooth integers with named `(LPF,GPF,mask/species)` | Rational coefficient `full`, original depth-four companion and `tail=full−depth4` | Finite prime alphabet / exact source and owner signature; infinite exponent depth in `full` | Universal exact algebra; accepted finite tables |
| CatalanRefocus B05 D5/D6 path measure | Odd canonical integer population `F` | `m(N)χ₄(N)/N²`, surplus `(m(N)−1)χ₄(N)/N²` | Approved unordered grouping grammar; source-incidence separately indexed | Universal grammar-relative identities; D3/D4 accepted finite observations |
| CC / CF physical paired study | Accepted +2 pair **occurrences** `o` | `B(x(o))`; signed `10^48` scaled mass interval | Original selected composite endpoint / first-owner assignment, Wave/window/Prefix/Shear and event frequency | Exact domain identities; accepted finite census |
| CatalanRefocus B02–B04 | Distinct factorial-anchored first-owner-11 integers | `χ₄(N)/N²`; optional signed/unsigned orbit and history diagnostics | `B=10!`, `W=210`, `r=11`, `L=2,000,000`; B03 uses `Q=2310` cofactor pairing | Exact finite first-owner population and rational certificates |
| Signed character count | Explicit integer set or occurrence cohort | `χ₄(N)` or native `χ₄(x)`, according to source schema | State whether root, physical coordinate or selected endpoint is signed | Separate integer-valued statistic |
| Unsigned physical mass/count | Same physical event cohort as corresponding signed study | Event count or sum of original absolute pair weights | Event-indexed; native positive/negative channels and denominator retained | Accepted finite observation |

**Weights never determine population membership.** Native physical inclusion conditions select the physical cohort first; signed arithmetic then weights that cohort. An intrinsic owner/species Euler shell selects an arithmetic set independently of any finite physical window.

## 7. Preservation checks on accepted finite checkpoints

All figures below are **historical accepted checkpoint values** with their original source populations. They are comparison anchors, not fresh experimental findings.

| Checkpoint | Original carrier and size | Relevant weight / comparison observation | Preservation rule |
|---|---|---|---|
| CC-07 whole physical source | 1,152 windows; 3,249,964 first-owner obstruction **occurrences** in 783,980 grouped source rows | Physical +2 signed mass in native owner/Wave/source groups | Fixed physical denominator and original `10^48` intervals retained |
| Whole source SQ/C relations | `NONE=3,249,458`, `AA=150`, `AB=356`, `BOTH=0` occurrence labels | Signed AA and AB pair mass belong to physical events | Relations label events once; actual source-pair counts `I,D` separate |
| SE-02 cap 211 | 46 odd-prime stages; 1,109 targeted fine rational records; 20,511 covered physical occurrences | Intrinsic `full/depth4/tail` coefficients plus physical signed enclosures | Original prime stage / hash / owner key and signed source kept |
| SE-02-X1 cap 509 | 96 odd-prime stages; 3,592 targeted rational rows; 63,082 covered occurrences | Selected physically targeted **keys**, intrinsic coefficient calculation | Reused accepted earlier stages; original receipts kept |
| SE-02-X1 cap 997 | 167 odd-prime stages; 7,443 targeted rational rows; 122,390 covered occurrences (3.7659% of fixed physical population) | AA 54, AB 158, BOTH 0 occurrence labels; Wave-specific signs | Exact scaled signed intervals at `10^48` retained, not replaced by displayed midpoints |
| CatalanRefocus B02/D3 | 41,559 factorial-anchor distinct integers; 41,588 admitted histories | Ordinary finite exact rational sum vs independent history surplus | Original B02 and D3 receipts/canonical integers unchanged |

The accepted **SE-02-X1 cap-997** signed physical AA/AB midpoint display, backed by stored integer-scale intervals, is:

| Wave | AA occurrences | AA signed midpoint | AB occurrences | AB signed midpoint |
|---|---:|---:|---:|---:|
| 30 | 48 | `+7.2328701390×10⁻²⁰` | 122 | `−5.3287365773×10⁻²⁰` |
| 210 | 1 | `−3.1833806557×10⁻²³` | 21 | `−3.6116361922×10⁻²⁰` |
| 2310 | 5 | `+1.6020851554×10⁻²⁰` | 15 | `−3.6709080616×10⁻²¹` |
| Combined | **54** | `+8.8317719138×10⁻²⁰` | **158** | `−9.3074635757×10⁻²⁰` |

As observed, the full cap-997 AA subtotal has a positive sign while the Wave-210 AA subgroup is negative. Any future phase-conditioned comparison should retain individual Wave and phase selection, original signed integer endpoints and owner/source placement keys, instead of replacing them with the combined midpoint.

**SE-02-X1 rational verification tiers:** The independent acceptance checked every one of the 7,443 coefficient key/source correspondences and exact `tail=full−depth4` identities. It separately recomputed 5,377 full and 5,377 depth-four coefficients; the remaining 2,066 are supported by the recorded generator/consistency/source/hash checks at their explicitly documented verification level. This note performs no new rational recalculation.

## 8. Optional *documentation-only* weight/domain join schema

The fields below are **suggested companion metadata** when a future cross-dataset comparison is expressly authorized. They are not edits to CC-07, SE-02, B02–D6 programs or file formats.

| Field | Meaning and compatible values |
|---|---|
| `source_project`, `source_run`, `source_file`, `source_hash` | Trace an original accepted source / manifest / immutable receipt |
| `carrier_type` | `canonical_integer`, `physical_pair_occurrence`, `grouped_physical_row`, `intrinsic_rational_coefficient`, or `cofactor_orbit` |
| `population_predicate` | Exact arithmetic support, physical event selection, factorial-anchor interval or owner-cap stage |
| `native_event_id`, `wave`, `window`, `host`, `prefix`, `shear`, `phase` | Historical physical coordinate and multiplicity when present |
| `pair_x`, `pair_x_plus_2`, `selected_endpoint`, `endpoint_side` | Keep physical weighting coordinate distinct from selected composite integer |
| `root_N`, `cofactor_a`, `cofactor_Q` | Arithmetic source integer(s), if the named study records them |
| `lpf`, `gpf`, `owner_axis`, `first_composite_owner` | Explicit integer source owner vs physical event owner |
| `species_full`, `species_5`, `historical_mask`, `sq_c_relation` | Source-indexed canonical exponents and verified projections |
| `square_cube_pair_counts`, `history_count`, `alternate_source_set` | Relational multiplicity, construction history and incidence are separate |
| `weight_kind`, `weight_argument`, `term_convention` | `intrinsic_chi4_over_N2`, `path_weighted`, `physical_B_at_pair_x`, `cofactor_pair`, `unsigned` etc. |
| `measurement_kind`, `count_unit` | Exact rational, signed character integer count, scaled interval, occurrence count, grouped coefficient |
| `scale`, `positive_lower`, `positive_upper`, `negative_lower`, `negative_upper` | Original integer enclosure certificate when physical signed mass is used |
| `evidence_class`, `verification_receipt`, `review_status` | Mathematical domain, historical acceptance and separate external-review status |

**Illustrative guard, not a fabricated joined observation:** if an intrinsic Euler coefficient and a physical owner row both carry `(r,g,σ)=(3,11,σ₀)`, record two rows with distinct `carrier_type`, `weight_argument` and source IDs. A third history-weighted row requires its own integer population and `m(N)` grammar. The shared owner/species label can then be compared as a deliberate multi-measure key, with no implicit equality between sums.

### 8.1 Optional read-only comparison order (future authorization only)

1. Identify the original dataset's carrier and verify run ID, source fingerprint and acceptance scope.
2. Record its native population predicate, owner assignment, event frequency and sign/weight argument.
3. Project **full source-exponent vectors** into the requested historical five-state/coarse-mask or D6 history coordinates without changing the source record.
4. Compare exact totals or enclosures **within the same selected carrier and weight** as a consistency/regression check.
5. When comparing distinct carriers or distinct weights, state the relationship as a separately named diagnostic and preserve the input totals as independent measurements.
6. Save any later analysis under a new versioned identifier following the Director's step authorization and review rule.

This Step 04 carries out the **documentation crosswalk only**. It neither launches new computations nor replaces native Prefix/Wave/Shear mathematics with a CRT-first surrogate. The earlier catalan series, accepted exact-rational coefficients, factorial-anchored proofs, and physical-event signed interval evidence stay in their original source systems.

## 9. Evidence classification and source index

### Catalan-local canonical guidance (unchanged)

- [01 — LPF/GPF Ownership and Species Horizons](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view) — ownership, square/higher horizons and first-composite conditions.
- [02 — Canonical Exact Species, Combinatorics and Ordering](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view) — full source indexing and one canonical exponent construction.
- [03 — Catalan Connection and Research/Test History](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view) — B02–D6 records, signed infinite products and historical physical datasets.
- [04 — Goldbach Interfaces and Deferred Research](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view) — optional target-dependent projection; remains outside this operation.
- [05 — Living Equation, Theorem and Bounds Registry](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view) — CR-CAT-001,003–018 and CR-PHY-001–011, CR-DATA-001–009.

### Accepted CatalanConstant checkpoint sources

- [CatalanConstant Running Research Ledger v19](https://drive.google.com/file/d/1q7x4QZoZJrJXF7j704fra3qi7lU1Y2Id/view) — CC/CF physical signed `B(x)`, native Prefix/Wave/Shear owner assignment, original `10^48` positive/negative enclosures, CC-07/SE accepted source counts.
- [SE-02-X1 mathematical acceptance](https://drive.google.com/file/d/1X4VQwoauUK38uphzRTHRdO1U8NZGHZop/view) — accepted cap509/997 rows, coefficient recomputation tiers and Wave-specific AA/AB signed midpoints.

### Earlier additive crosswalk notes (unchanged)

- [01/05 — Canonical-to-Historical Exact Species](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view).
- [02/05 — SQ/C Sources versus Histories](https://drive.google.com/file/d/1wURJ14ByJV8ze89dcIb26C6d1TUa-ZW9/view).
- [03/05 — Count Semantics and Owner Dictionary](https://drive.google.com/file/d/1fHfwTYl7BxJPRe9C7pfhBAuIq4VyrNrH/view).

**Evidence classes:** Universal series/pair identities are `UNIVERSAL_EXACT` within their stated domains; physical first-owner and cofactor transport are `EXACT_DOMAIN_RESTRICTED`; accepted counts, signed integer intervals and rational reductions are `EXACT_FINITE_COUNT`; new suggested comparison metadata are `PROPOSED_CROSSWALK`; any later execution or 5UP-wide adoption remains separately reviewed/deferred.

## 10. Completion and stop boundary

This is **Document 04 of 05 only**. The next separately authorized step, **05/05**, is the append-only theorem/evidence index and external-review adoption boundary. No canonical guidance, historical run data, stage receipts, output source, research plan or Lean kernel was edited or replaced in this step.

# CatalanRefocus — Step 03: Catalan connection, exact methods, and historical test record

**Date:** 2026-10-19  
**Record class:** Analytic connection and reproducibility chronology across CatalanRefocus Branches 01–05/D6.  
**Status:** `UNIVERSAL_EXACT` for specified generating-function, ownership, character, and convergence identities; `EXACT_DOMAIN_RESTRICTED` for anchored finite-window formulas; `EXACT_FINITE_COUNT` for audited B02–D4 populations; `DEFERRED` for explicitly parked control experiments; `DEVELOPMENT_TESTED` for D6 software stage preceding its new real-data run.  
**Related:** [Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [Goldbach](04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md) · [Registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's research prompts and preserved study boundaries

> **Part 1, creation directive:** “Make a folder in the `~/Development/CatalanResearch/` folder called ‘CatalanRefocus’ ... This way we can look at the research in a bubble or incorporate it at a later time. There is definatly Goldbach proof related discovery, but there may be other usefull connections that we should explore.”
>
> **Part 1, primary algebraic question:** “Exact algebraic bridge: prime sieve PIE vs signed Catalan ownership” — expanded by the Director to “with(or in relation to) Exact Species Partitions.”
>
> **Part 1, additional test:** “Can we add an additional test - without removing anything from the current test line - to split the exponent species? Consider a cube species.”
>
> **Part 2, breadth and computational discipline:** “both counts, we can address computational issues through design.”
>
> **Part 2, infinite-set revision:** “I guess the window step was only for the goldbach relationship thinking about it. As we are using sets having infinite sequences is still valid as long as the operation maintains the well ordered state.”
>
> **Part 2, ancillary experiments:** “three thoughts cross my mind as side tests - 1 testing different exponents for Catalans function, so instead of the squares take the cubes. - 2 Test Catalan function for even numbers. - 3 Same formula but instead of odd numbers, prime numbers. ... I want this to derail the main research in no way.”
>
> **Part 2, deferred-control decision:** “Agreed. Create a future path for these so we can evaluate it against the results later. Just add them as a note to test later in the documentation and lets proceed.”
>
> **Part 2, evidence methodology:** “Stop conflating technical restrictions with mathimatical analysis” and “New evidence does not necessarily require ChatGPT to recreate a specific research project.”
>
> **Part 2, documentation directive:** “Neutral language documentation of all theorems proofs and identities that we have proven arithmetically to infinity, or within specific bounds those can be stated as well. ... Clearly state anything that has been determined ‘to infinity’ or with some arithmetic certainty.”

These are operative research and archival instructions. CatalanRefocus is a self-contained research branch, its canonical species exist independently of a Goldbach window, and its accepted evidence is preserved as historical data with explicit result domains.

## 2. Catalan's constant and the species-PIE bridge

For odd positive integers, let `χ₄(n)=+1` when `n≡1(mod 4)`, `−1` when `n≡3(mod 4)`; for even integers `χ₄(n)=0`. For complex `s` with `Re(s)>1`, define

\[
\boxed{\beta(s)=\sum_{n\ge1}\frac{\chi_4(n)}{n^s}
=\prod_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1}},
\qquad \boxed{G=\beta(2)}.
\]

Absolute convergence follows from `Σ_n n^{-Re(s)}<∞`. It validates rearrangement by disjoint prime-exponent species, LPF or GPF shells, and source-incidence classes. A fixed GPF shell uses a **finite prime-source alphabet** with **infinite exponent depth**; a fixed LPF shell admits infinitely many larger sources, and its Euler product converges for `Re(s)>1`.

### 2.1 The exact finite-alphabet signed owner identity (`UNIVERSAL_EXACT` for finite alphabet)

For finite odd-prime alphabet `P`, write `z_p=χ₄(p)/p²` and `G_P=∏_{p∈P}(1−z_p)^{-1}`. The signed LPF-`p` contribution within this alphabet is

\[
\boxed{F_p^{\rm LPF}(P)=(U_p-1)\prod_{q\in P,\,q>p}U_q
=G_P z_p\prod_{q\in P,\,q<p}(1-z_q)},
\quad U_p=(1-z_p)^{-1}.
\]

**Method:** weighted inclusion–exclusion over the smaller sieve primes telescopes to the disjoint assignment by first prime owner. Every integer in the finite alphabet contributes to exactly one `LPF=p` shell. The prime singleton `p` can be separately subtracted when the application is restricted to physical composite strikes.

### 2.2 Complete exponent markers (`UNIVERSAL_EXACT` coefficientwise)

The Branch 01 local marked factor for an odd prime `p` was

\[
\boxed{L_p(u,v,w,t)=1+uz_p+\frac{t v z_p^2+w z_p^3}{1-v z_p^2}}.
\]

Here `u` records singleton exponent-one sources, `v` records the total number of elementary square blocks, `w` records sources with cube corrections, and `t` records sources whose **total exponent** is positive and even. The finite product `Φ_P=∏_{p∈P} L_p` gives the full species-resolved signed Euler algebra. PIE and LPF first-owner partitioning agree coefficientwise after source exponent normalization. Later Branch 04 work also included source-sign markers distinguishing the sign-bearing primes inside `R` and `C` of `N=RS²C³`.

A new **largest allowed prime** `r` produces the smooth-alphabet change

\[
\boxed{\Delta_r\Phi=(L_r-1)\Phi_P}.
\]

This describes introduction of a new GPF-eligible source. Introducing `r` to the **sieve** instead selects a new LPF first-owner composite population and uses the physical conditions summarized below. The same source-indexed species markers can be attached to each selected population.

## 3. Branch 02: actual physical Catalan contributors and exact PIE

Set `m=10`, `B=10!=3,628,800`, `W=2·3·5·7=210`, `r=11`, `L=2,000,000`, and `I=(B,B+L]`. By factorial anchoring, the newly composite-first-owned positions at prime `r` satisfy

\[
\boxed{n=B+s\in I,\quad r\mid n,\quad\gcd(s,W)=1,\quad n\ge r^2.}
\]

For exact `r`-exponent `e`, the cofactor conditions are `n=r^e a`, `gcd(a,rW)=1`, and the finite interval plus square threshold. The exact rational Catalan contribution is

\[
\boxed{C_r(B,L)=\sum_{e\ge1}\frac{\chi_4(r)^e}{r^{2e}}
\sum_{\substack{B<r^e a\le B+L\\ \gcd(a,rW)=1\\r^e a\ge r^2}}
\frac{\chi_4(a)}{a^2}}.
\]

The `r`-adic first-offset lifting rule ends the finite exponent summation at the actual local power horizon. The signed and unsigned owner-exponent counts have exact inclusion–exclusion floor formulations. For example, with `H(x)=Σ_{1≤a≤x}χ₄(a)` and the square activation applied, signed raw `r^e` divisibility counts are recovered through Möbius sums of `H(⌊(B+L)/(r^ed)⌋)−H(⌊B/(r^ed)⌋)` over `d|W`, with the appropriate character factors. Exact exponent populations are obtained by subtraction of adjacent divisibility levels.

### B02 acceptance — finite exact record

The original local run used eight workers, candidate chunks, a maximum runtime argument of 570 seconds, and exact species classification. Its reported acceptance is:

| Owner-11 exact exponent | Physical integers | Signed integer count |
|---:|---:|---:|
| 1 | 37,780 | −2 |
| 2 | 3,435 | +3 |
| 3 | 313 | −3 |
| 4 | 28 | 0 |
| 5 | 3 | +1 |
| ≥6 | 0 | 0 |
| **Total** | **41,559** | **−1** |

The completed exact-rational reduction produced **27 canonical species cells** and five owner-exponent classes. The total physical signed reciprocal-square contribution is approximately

\[
\boxed{C_{11}\approx-7.593742563676762\times10^{-14}.}
\]

The accepted positive mass is approximately `+1.0172881583×10⁻⁹`, with negative mass approximately `−1.0173640957×10⁻⁹`; cancellation was evaluated from exact rational ledger terms, and displayed decimals are presentation values. The data record preserves every physical integer's species and exact signed contribution.

The transcript documents an independent PIE population audit, the capped preliminary reducer, and the successful resuming exact reducer (`EXACT_REDUCTION_COMPLETE 41559 canonical_species_cells 27 owner_exponent_cells 5`). The accepted dataset lives at `runs/B02-m10-L2m-v1/` with raw chunks, analysis, parameters, manifest, and independent verification.

## 4. Branch 03: non-lossy PIE, cofactor anti-periods and species orbits

Let `Q=rW`, which is `2(mod 4)` in the factorial-anchor regime considered. For a cofactor `a` coprime to `Q`,

\[
\boxed{\chi_4(a+Q)=-\chi_4(a)}
\]

and the physical integer `r^e a` has a counterpart `r^e(a+Q)` in the same exact owner-exponent progression when both lie in the selected finite interval. The paired reciprocal-square identity is

\[
\boxed{\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).}
\]

Cofactor square/cube species may transition across the two endpoints; the signed character flip is retained exactly. The Branch 03 marked-PIE implementation was designed to restore species after adding any overlapping sieve divisor's prime exponent, preserving coefficientwise equality.

**Accepted B03 run:** 125 marked-PIE Parts, **166,235 signed PIE overlap terms**, **41,559 physical roots**, 27 nonzero physical joint species coefficients; 91 intermediate joint labels with 64 zero-net rational labels; **20,235 opposite-character pairs** and **1,089 unpaired positions** across 1,304 cofactor orbits. The verified orbit data recorded **139** transition types in the first B03 classification. Independent prime rechecks completed.

**Historical repair:** the producer's first finalization attempted to index an absent owner-exponent class `6` in the B02 aggregate. The repaired finalizer treated an absent accepted class as zero, reused all 125 saved Parts, and completed `B03_PIE_COMPLETE ... B02 EXACT_ALL_CLASSES_MATCH zero_owner_exponents ['6']`. A multiple of `11⁶` can occur in the physical interval while remaining earlier-owned by prime 3; this is a concrete illustration of the exponent-versus-first-owner distinction.

## 5. Branch 04: symbolic source projectors, binary squaring and native wave transport

Branch 04 derived a local prime-power progression projector. For `a_k=a₀+kQ`, `p∤Q`, and `h≥1`, there is a unique residue `k_{p,h} (mod p^h)` satisfying `p^h|a_k`; these residues lift via

\[
\boxed{k_{p,h+1}=k_{p,h}+t_{p,h}p^h,\quad 0\le t_{p,h}<p.}
\]

If `M_p(h)` denotes the complete local Exact Species marker of exponent `h`, the telescoping projector is

\[
\boxed{\mathcal P_p(k)=1+\sum_{h\ge1}\bigl(M_p(h)-M_p(h-1)\bigr)
\mathbf1_{p^h\mid a_k}.}
\]

It equals the exact marker at `v_p(a_k)` and has an explicit local termination condition in any finite orbit. The three-way equivalence was derived between collision-correct PIE, the first-owner physical population, and prime-power-ray projectors, coefficient by coefficient. The symbolic fixture produced 72 physical positions, 212 PIE terms and six matching species coefficients.

The Director additionally proposed repeated-squaring levels using `2^X`; the developed representation retains these binary squaring levels alongside the canonical square-block depth and an independent cube-presence flag. This distinguishes **how an exponent can be constructed** from **the unique normalized exponent**.

**B04 real-data acceptance:** 32 shards, **41,559** positions, **1,304** orbits, **20,235** opposite-sign pairs, **1,089** unpaired positions, **27/27** matched exact rational joint classes, **186** full-signature transition types, and ten checked nonzero native host-wave changes. The log reports `B04_INDEPENDENT_VERIFIED ... binary_changes 12369`.

The corrected binary measurement decomposes all 20,235 pairs as:

| Binary-profile comparison | Pairs |
|---|---:|
| Singleton level changed only | 11,540 |
| Higher squaring levels changed only | 315 |
| Both changed | 514 |
| Profile unchanged | 7,866 |
| **Total** | **20,235** |

Thus 829 pairs changed higher squaring levels; all 829 also changed square-block count in this cohort. Another 43 pairs changed cube-correction presence. The six-dimensional signature includes modulo-4 sign-source counts, so the corrected measurement compares the intended level coordinates directly.

**Historical computational repair:** a Python 3.12 integer-to-string digit limit interrupted the first exact-rational serialization; the resumed run with `PYTHONINTMAXSTRDIGITS=0` completed and was independently verified. This repair preserved rational values, owner/species identities and accepted earlier datasets.

**Signed orbit boundary measurement:** paired mass approximately `−4.2545895951×10⁻¹⁵`; unpaired boundary mass `−7.1682836042×10⁻¹⁴`; total `−7.5937425637×10⁻¹⁴`. Roughly 94.4% of the final residue's magnitude lay in the unpaired component of this specific finite window. This is a finite exact-data decomposition reported by the Branch 04 analysis.

## 6. Branch 05: infinite canonical populations, construction paths and the Catalan product

The Director's indexed source design yields two separate measures on every population `F`:

\[
\boxed{C_F=\sum_{n\in F}\frac{\chi_4(n)}{n^2}},\qquad
\boxed{C_F^{\rm paths}=\sum_{n\in F}m(n)\frac{\chi_4(n)}{n^2}},\qquad
\boxed{\Delta_F=C_F^{\rm paths}-C_F}.
\]

Catalan's constant is the ordinary unique-integer series over all odd positive integers. The path-weighted series is a separately defined, convergent combinatorial diagnostic. For each odd prime, with `z=χ₄(p)/p²` and `Part(t)=∏_{j≥1}(1−t^j)^{-1}`:

\[
\boxed{U_p(z)=\frac1{1-z}},\qquad
\boxed{V_p(z)=z+(1+z^3)\operatorname{Part}(z^2)},
\]

\[
\boxed{D_p(z):=V_p-U_p
=(1+z^3)\left[\operatorname{Part}(z^2)-\frac1{1-z^2}\right]}. 
\]

At real `z=±p⁻²`, `D_p(z)>0`; it begins at `z⁴` and is `O(p⁻⁸)`. The infinite products converge absolutely at `s=2`, and with `d_p=(1-z_p)D_p(z_p)>0`,

\[
\boxed{G_{\rm paths}=G\prod_{p>2}(1+d_p)>G.}
\]

Within individual signed owner shells the surplus is determined by an exact difference of their `V` and `U` factors, and may exhibit character-dependent signs. An unsigned companion evaluation replaces each `z_p` by `p⁻²`.

**D3 full finite ledger:** 41,559 canonical integers, 41,588 permitted histories, 29 extra histories. There were 41,530 integers with one history and 29 with two. The finite signed ordinary total was approximately `−7.5937425637×10⁻¹⁴`; path-weighted total `−1.0713518112×10⁻¹³`; extra-history signed surplus `−3.1197755480×10⁻¹⁴`; unsigned surplus `+1.3875634080×10⁻¹²`. D3 reported 18 contributor-family classes and 18,833 GPF groups; the verification receipt reconciles exactly with B02 and the optional B04 cross-check.

**D4 finite reconstruction:** 28 extra-history integers `11⁴a`, with `a` ranging over the exact 28-value cofactor set, and the cross-source integer `11·13⁴·17=5,340,907`. The 29 integers were independently reconstructed from 263 candidate fourth-power configurations and reconciled with the D3 aggregate's exact rational totals. There were 14 positive-character and 15 negative-character extra-history integers. This demonstrates source location as a distinct arithmetic coordinate: in 28 cases the repeated-square source equals the LPF owner; in the one cross-source case it is strictly between LPF and GPF.

**D5 universal transfer:** prime-source partition counts multiply; source cofactor bands extend to arbitrary odd LPF `r` and fourth-power source `p≥r`; the signed owner-shell sums are exact:

\[
\boxed{J^U_{r,g}(s)=(U_r-1)(U_g-1)\prod_{r<p<g}U_p},\qquad
\boxed{J^V_{r,g}(s)=(V_r-1)(V_g-1)\prod_{r<p<g}V_p},\ \ r<g.
\]

**D5 canonicalization:** one normalized SQ-B higher-even-power contributor per source, one cube correction for odd exponent ≥3, explicit LPF-forward traversal and GPF combinatorial ownership. Historical square-block grouping multiplicities remain an independent comparison.

## 7. D6 mathematical results and the next targeted study

Define the ordinary one-history and alternate-history local factors

\[
\boxed{W_p=1+z_p+z_p^2+z_p^3+z_p^5},\qquad
\boxed{A_p=z_p^4+\frac{z_p^6}{1-z_p}},\qquad U_p=W_p+A_p.
\]

For fixed odd LPF `r` and GPF `g>r`, define `R₀=W_r−1,R₁=A_r`, `G₀=W_g−1,G₁=A_g`, `I₀=∏_{r<p<g}W_p`, `I₁=∏_{r<p<g}U_p−I₀`. Then

\[
\boxed{J_{abc}=R_a I_b G_c\quad(a,b,c\in\{0,1\})},
\quad
\boxed{\sum_{a,b,c}J_{abc}=(U_r-1)(U_g-1)\prod_{r<p<g}U_p}.
\]

These eight incidence classes partition **canonical occurrences** by whether alternate histories exist at the LPF, at one or more interior primes, and at the GPF. For real `s>1` and every nonempty class, the signed classification theorem is

\[
\boxed{\operatorname{sgn}J_{abc}=\chi_4(r)^{1-a}\chi_4(g)^{1-c}}.
\]

An independent source-marker `K_p(z;t_p)=W_p(z)+t_p A_p(z)` identifies exact alternate-history **source sets**. The D6 LPF-first telescoping identity assigns the total extra-history multiplicity to successive ascending prime sources:

\[
\boxed{m(n)-1=\sum_{i=1}^k(m_i-1)\prod_{j<i}m_j}.
\]

**D6 D4 specialization:** class `100` contains 28 integers/28 extra histories with signed surplus `+3.85886×10⁻¹⁵`; class `010` contains one integer/one extra history with `−3.50566×10⁻¹⁴`; their sum is the accepted `−3.11978×10⁻¹⁴`. These are finite signed surplus figures attached to the accepted D4 cohort. The universal incidence-class identity itself weights each canonical integer once.

**D6 execution checkpoint:** the package `5UP_CatalanRefocus_B05_D6_ExactIncidenceAndLPFFirstSurplus_2026-10-19_v1.zip` supplied a new source-incidence producer, independent verifier and three passing development tests. Its requested full-data inputs are the existing `runs/B05-D3-B02-m10-L2m-v1/parts/` shards. The recorded launch commands are:

```bash
cd ~/Development/CatalanResearch/CatalanRefocus
python3 scripts/run_b05_d6_source_incidence.py \
  --d3-run runs/B05-D3-B02-m10-L2m-v1 \
  --run-id B05-D6-source-incidence-v1 \
  --max-seconds 570
# after B05_D6_SOURCE_COMPLETE
python3 scripts/verify_b05_d6_source_incidence.py \
  --d3-run runs/B05-D3-B02-m10-L2m-v1 \
  --d6-run runs/B05-D6-source-incidence-v1
```

**Next evidence field:** record the new D6 full-run producer receipt and independent verification alongside the existing 41,559-integer cohort. Existing D3 Parts are already present in the uploaded `CatalanRefocus/runs/B05-D3-B02-m10-L2m-v1/parts/` folder; its Parts remain part of the historical evidence archive.

## 8. Deferred Catalan controls (Director-authorized future path)

1. **Denominator exponent:** compare `β(2)=G`, `β(3)=π³/32`, and `β(4)` with the same source/species taxonomy. For general real `s>1`, weights change as `χ₄(n)/n^s`, while ownership and source exponents remain fixed.
2. **Even-number extension:** the original character vanishes at even integers. With `n=2^j m` (`j≥1,m` odd), an odd-part-character extension has exact sum `β(s)/(2^s−1)`, equal to `G/3` at `s=2`.
3. **Prime-only population:** `P_χ(s)=Σ_{p>2}χ₄(p)p^{-s}`, selecting the P-A prime singleton family. Euler logarithms give `log β(s)=P_χ(s)+Σ_{p>2}Σ_{j≥2}χ₄(p)^j/(jp^{js})` for real `s>1`.

These three are stored in `notes/19_B05_DEFERRED_BETA_POPULATION_CONTROLS_2026-10-19.md` with status `DEFERRED / DESIGN NOTE` and a future comparison gate after primary D6 work.

## 9. Research evidence methodology and data integrity

The research retains three independently labeled types of evidence: (a) symbolic universal mathematical identities with explicit domain hypotheses, (b) exact bounded arithmetic counts and rational certificates, and (c) execution or verification receipts from local computational runs. Historical fixes are recorded as software provenance. The data-access state of any particular assistant session is a separate archival fact from the existence or arithmetic status of a user-owned completed run.

**Primary source tree:** `CatalanRefocus/math/01,02,04,08,09,13,15,20,22,25,26,30,31` and `CatalanRefocus/notes/03,05,06,10,11,14,16,18,19,21,23,24,27,28,29,32`; `CatalanRefocus/runs/B02-m10-L2m-v1`, `B03-local-MarkedPIE-v1`, `B03-local-OrbitSpecies-v1`, `B04-real-m10-L2m-v1`, `B05-D3-B02-m10-L2m-v1`; original Part 1 and Part 2 transcripts. The predecessor `CatalanResearch` workspace retains its separate T-stage research history.

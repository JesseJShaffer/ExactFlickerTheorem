# Batch 095 — Primorial-period transfer and the exact physical-prefix tail budget
**2026-10-15 | ProjectReview / InitialTesting_UnorganizedDownloads_Review | Source-preserving research audit**

**Scope:** 7 historical source datasets carried forward with matched original hashes; 2 directly re-audited source tables; 59 numbered findings; four independent/complementary runnable audits; **22,877,086 instrumented evaluations**, no unexpected failures. The integer-position checks, per-row source equalities, and scalar CRT checks have different granularity and are not independent theorem proofs.

## Executive mathematical conclusion

Batch 094 gave the genuinely modular certificate `T_z(E)>B_z(E)` for Goldbach, where `T_z` is the physical small-prime paired survivor count and `B_z` is the filtered larger-prime endpoint incidence. Batch 095 isolates the mathematically missing component: **physical-prefix discrepancy**. Period averages give an exact universal *full-wheel* incidence ratio, but the relevant Goldbach carrier usually contains no complete primorial period.

Let even E≥6, z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋, and let S_z be the small-prime paired survivors on the odd interior half-carrier (a>z, a≤E/2, b=E−a). Write T_z=|S_z|. For q prime with z<q≤H, let B_q count *proper* q-divisibility incidence on each endpoint of every survivor. Then B_z=Σ_q B_q and

$$\boxed{G(E)=T_z(E)-B_z(E)+D_z(E)+SS_z(E)\ \ge\ T_z(E)-B_z(E).}$$

On a complete CRT wheel for the primes ≤z together with a fixed tail q, q contributes **exactly 2/q per small-sieve survivor** before proper-endpoint corrections. Consequently define the *signed physical-prefix discrepancy*

$$\boxed{\Delta_z(E)=B_z(E)-2T_z(E)\sum_{z<q\le H\atop q\text{ prime}}\frac1q.}$$

This gives the exact universal identity

$$\boxed{T_z-B_z = T_z\left(1-2\sum_{z<q\le H}\frac1q\right)-\Delta_z.}$$

A proof of both `2Σ(1/q)<1` and `Δ_z<T_z(1−2Σ1/q)` for all admissible even E would establish strict modular capacity; **those inequalities are not universally proved here**. If `T_z>B_z` fails at some target, `T_z>B_z−D_z` is a weaker independent sufficient inequality since G≥T−B+D.

## Physical-prefix counterexample to naive period transfer

For E=50, z=4, H=6, base wheel P_z=6, and the sole tail prime is q=5. The combined period P_zq=30 has five small-sieve-admissible residues and two raw tail endpoint incidences, so its **period margin is +3**. But the valid *midpoint-only subwindow* a=b=25 contains T=1 survivor and B=2 endpoint incidences, so **the prefix margin is −1**. This does not refute the full-interior conjecture; it proves full-period positivity does not automatically transfer to arbitrary shorter physical placements.

## Primary finite results

| E | z | Interior T_z | Filtered B_z | D_z | U_z=B_z−D_z | T_z−B_z | Status |
|---:|---:|---:|---:|---:|---:|---:|---|
| 50 | 4 | 4 | 2 | 0 | 2 | +2 | fresh SPF + CRT |
| 182 | 6 | 9 | 8 | 2 | 6 | +1 | fresh SPF + CRT |
| 286 | 7 | 11 | 4 | 2 | 2 | +7 | fresh SPF + CRT |
| 10,006 | 22 | 195 | 145 | 31 | 114 | +50 | fresh SPF + B094 CRT |
| 100,000 | 47 | 1,714 | 1,363 | 310 | 1,053 | +351 | fresh SPF + B094 CRT |
| 1,000,000 | 100 | 12,837 | 11,224 | 2,177 | 9,047 | +1,613 | fresh SPF + B094 CRT |
| 10,000,000 | 216 | 95,188 | 83,036 | 14,513 | 68,523 | +12,152 | Batch 094 CRT, not fully rerun in this batch |

**Independent SPF coverage:** 11,693 even targets (all even E from 6 through 20,000 plus specified and spaced samples to one million), 5,453,398 paired small-sieve survivors classified, 0 mismatches with original target table, 0 negative-margin cases and 0 zero-margin cases in the sampled **interior** carrier. Minimum sampled relative margin: E=182, (T−B)/T=1/9.

**Exact CRT-prefix coverage:** 664 targets through 1,332, comparing residue-class CRT counts against a separate direct divisibility loop; 0 disagreements.

**Full historical table reconciliation:** all 99,996 source carrier records and all 28,872 proxy records passed exact species/owner equations. The previously reported finite `4U≤3T` observation also persists. File tails in the owner-detail tables remain incomplete as recorded in Batch 092.

### Quantitative discrepancy budget (approximate decimals, exact defining identity)

| E | 2Σ(1/q) | Ideal T(1−2Σ1/q) | Signed Δ | Exact T−B |
|---:|---:|---:|---:|---:|
| 50 | 0.400000 | 2.40 | 0.40 | 2 |
| 10,006 | 0.694679 | 59.54 | 9.54 | 50 |
| 100,000 | 0.721753 | 476.92 | 125.92 | 351 |
| 100,002 | 0.721753 | 853.66 | 265.66 | 588 |
| 1,000,000 | 0.790526 | 2,689.02 | 1,076.02 | 1,613 |
| 10,000,000 | 0.790993 | 19,894.96 | 7,742.96 | 12,152 |

The period model is **not** a valid standalone physical bound. For E=1,000,000, the base primorial P_z has **37 decimal digits**, although its entire interior interval spans fewer than 500,000 integers. Physical-prefix corrections are structural, not an ignorable final partial period.

The experimental proposal `Δ_z(E)/T_z(E)≤0.10` fails already at E=3,074 (≈0.158185). In the sampled E≥100,000 range the maximum is ≈0.097546 at E=480,002. Neither threshold is a theorem.

## Audit scopes and actual check accounting

| Audit | Scope | Instrumented evaluations | Outcome |
|---|---|---:|---|
| SPF and tail-horizon physical endpoint reconstruction | 11,693 targets | 21,941,936 | PASS |
| Exact wheel residue + proper-tail CRT prefix | 664 targets | 219,572 | PASS |
| Full original capacity/proxy source identities | 99,996 + 28,872 source rows | 715,464 | PASS |
| Prime-reciprocal and wheel-span diagnostics | 15 numerical scenarios + 13 wheel diagnostics | 114 | PASS |
| **Total** | **Nonhomogeneous checks; no hidden array operations counted** | **22,877,086** | **0 unexpected failures** |

**Counting caveat:** In the primary SPF audit, the reported instrumented total includes explicitly indexed endpoint-factor positions and identity evaluations; the vectorized operations are not 21 million separate logical proof obligations. The CRT audit uses literal integer residue calculations, independent of primality of complementary endpoints.

## Historical source custody and evidence lineage

| Ref | Read-only original link | Bytes | SHA-256 | Review status |
|---|---|---:|---|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | custody + B094 context |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | directly re-audited |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | directly re-audited |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | custody + B094 context |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | custody + B094 context |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | custody + B094 context |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | custody + B094 context |

The historical originals were read and hashed, never overwritten. Batch 094's [prior mathematical handoff](https://drive.google.com/file/d/1mgSjwTu_elNfRNCIdf2o1nCjw8v2WVE6/view) supplies the earlier large-target CRT experiments and is referenced but not counted as a new original data source.

## Universal CRT physical-prefix formula (theorem interface)

Fix the base wheel P_z and allowed residue set R_z(E). For each r∈R_z, define

$$k_\mathrm{lo}(r)=\lceil(\ell-r)/P_z\rceil,\quad k_\mathrm{hi}(r)=\lfloor(h-r)/P_z\rfloor.$$

The physical carrier has \(T_z=\sum_{{r\in R_z}}\max(0,k_\mathrm{hi}-k_\mathrm{lo}+1)\). For each q∈(z,H], inverse \(v_q=P_z^{{-1}}\bmod q\) exists. The two tail arithmetic progressions within this finite k interval are

$$k\equiv-rv_q\pmod q,\qquad k\equiv(E-r)v_q\pmod q.$$

Counting both gives the raw q endpoint incidences, followed by subtraction for a=q or E−a=q where present. These formulas were independently replicated in `batch095_crt_prefix.py`. **They do not assume prime-pair existence.**

### Exact full-period/prefix contrast and error ceiling

For an integer run of n_r consecutive k values in residue r, each q-hit congruence contains either ⌊n_r/q⌋ or ⌈n_r/q⌉ solutions. Therefore the signed error per endpoint residue is bounded in magnitude by 1; summing gives the rigorous but typically ineffective bound \(|\Delta_z|\le2|R_z(E)|\,\pi(z,H)\), where \(\pi(z,H)\) is the number of primes in (z,H]. This broad ceiling becomes useless when the primorial wheel is far longer than the physical window. The next proof should exploit the **correlations of the translated residues** and cancellation between q hits, not merely bound each residue-class error independently.

## 5UP/V69 schematic Lean theorem chain — uncompiled

```lean
-- Schematic only. Use kernel definitions already present in FiberSpaceCombined.
-- H E := Nat.sqrt (E - 3)
-- z E := Nat.ceilCubeRoot E
-- S E := physicalInterior E |>.filter (smallPrimePairedSafe E (z E))
-- T E := (S E).card
-- tailHit E a q := Nat.Prime q ∧ z E < q ∧ q ≤ H E
--                     ∧ ((q ∣ a ∧ q < a) ∨ (q ∣ E-a ∧ q < E-a))
-- B E := ∑ a ∈ S E, ∑ q in primeTail E,
--         (if q∣a ∧ q<a then 1 else 0) +
--         (if q∣(E-a) ∧ q<E-a then 1 else 0)
-- rationalAvg E := 2 * ∑ q in primeTail E, (1 / (q : ℚ))
-- signedPrefixError E := (B E : ℚ) - (T E : ℚ) * rationalAvg E
-- theorem exact_prefix_decomposition E :
--    (T E:ℚ) - (B E:ℚ) =
--      (T E:ℚ) * (1 - rationalAvg E) - signedPrefixError E := by ring
-- theorem capacity_from_prefix_budget E
--     (havg : rationalAvg E < 1)
--     (hplace : signedPrefixError E < (T E:ℚ) * (1-rationalAvg E)) :
--     0 < goldbachPairCount E := by
--   -- use the proved combinatorial bound goldbachPairCount ≥ T - B
--   ...
```

**Requested independent lemmas for Sol:** (i) physical-prefix CRT exact count; (ii) global prime reciprocal upper bound appropriate for z(E),H(E); (iii) strict signed physical-prefix discrepancy budget, without Goldbach counts in the premise; (iv) alternative compensated capacity certificate `T>B−D` via same-endpoint second intersections; (v) finite small E/base cases and the E=50 restricted-window counterexample to guard against false carrier transfer.

## Numbered source-linked and derived findings

**Evidence classes:** **S** = historical original/source custody, **M** = universal arithmetic consequence of explicit definitions, **F** = finite experiment/observed counterexample, **R** = recommended future formalization; M statements are *mathematical derivations*, not Lean-compilation claims.

### S — Original source distinctions

#### PR-095-001 · S
The seven original capacity/owner tables are preserved byte-for-byte; each matches the previous custody hash and size. | S01–S07

#### PR-095-002 · S
The CRT proxy by-owner file has 776,669 prime-owner entries; the proxy target summary is a different granularity. | S01,S02

#### PR-095-003 · S
The capacity target table has both total and interior carriers, 49,998 entries each through E=100,000. | S03

#### PR-095-004 · S
Interior carrier means lower endpoint a>z, where z is the ceiling cube root of E. | S03

#### PR-095-005 · S
The source species columns distinguish PP, PS, SP, SS after the cube-depth sieve. | S02,S03

#### PR-095-006 · S
The LPF-first-owner composite table and the small-prime exclusive-coverage table represent different sieve stages. | S05,S06

#### PR-095-007 · S
Historical owner tables have incomplete trailing groups; those records must not be promoted to complete owner partitions. | S05,S06; Batch 092

#### PR-095-008 · S
The source extremal CSV is a compact finite summary, not an all-target analytic theorem. | S07

#### PR-095-009 · S
The source CRT density forecast is not a replacement for exact physical-prefix enumeration. | S03,S04

#### PR-095-010 · S
The exact target populations in S03 give T=G+PS+SP+SS on both physical carriers. | S03

### M — Exact mathematical results

#### PR-095-011 · M
For every even E≥6, z=⌈E^(1/3)⌉ and H=⌊√(E−3)⌋ define different cutoff roles: the small sieve and the global owner horizon.

#### PR-095-012 · M
An interior complementary pair uses an odd a with max(3,z+1)≤a≤E/2 and b=E−a.

#### PR-095-013 · M
Every small-prime strike p≤z on an interior endpoint is automatically proper because both endpoints exceed z.

#### PR-095-014 · M
The interior paired CRT residue set modulo P_z=∏_{p≤z}p removes a≡0 and a≡E (mod p) for every odd p≤z and requires a odd.

#### PR-095-015 · M
The number of admissible residues in a complete base wheel is ∏_{3≤p≤z}(p−1 if p|E else p−2), with odd parity fixing one residue modulo 2.

#### PR-095-016 · M
For any residue r modulo P_z, its physical contribution is the exact count of integers k with a=r+kP_z in the actual interior interval.

#### PR-095-017 · M
For a tail prime q>z, CRT gives the two possible hit progressions k≡−rP_z^{-1} and k≡(E−r)P_z^{-1} (mod q).

#### PR-095-018 · M
The two endpoint hits at one q may coincide when q divides E; they remain TWO endpoint incidences, not one.

#### PR-095-019 · M
To count proper tail strikes, subtract the exceptional positions a=q or b=q if any lie in the physical carrier and survive the base sieve.

#### PR-095-020 · M
For every surviving composite endpoint x≤E−3, x has exactly two prime factors with multiplicity; x cannot contain three factors >z.

#### PR-095-021 · M
In the tail owner ledger, the larger semiprime cofactor can exceed H; therefore counting all distinct factors of x is NOT the same as counting admissible owner generators ≤H.

#### PR-095-022 · M
Let k_z(x) count proper prime generators z<q≤H dividing x. Then k_z(x)∈{0,1,2} on base survivors.

#### PR-095-023 · M
The exact endpoint-incidence correction is U_z=B_z−D_z, with D_z=Σ(choose(k_z(a),2)+choose(k_z(b),2)).

#### PR-095-024 · M
The four species give T=PP+PS+SP+SS, C=PS+SP+SS, U=PS+SP+2SS.

#### PR-095-025 · M
Consequently the compensated identity is G=T−B_z+D_z+SS_z, and the modular-only union bound is G≥T−B_z.

#### PR-095-026 · M
Therefore T_z>B_z is a universal sufficient condition for a Goldbach witness, but it has not been proved for every E.

#### PR-095-027 · M
For q>z, the raw full P_zq period has exactly 2|R_z| endpoint q-incidences and q|R_z| base survivors; its incidence ratio is 2/q.

#### PR-095-028 · M
Across the complete combined wheel for all q∈(z,H], the raw full-period incidence ratio is exactly Σ_{z<q≤H}2/q.

#### PR-095-029 · M
For the physical carrier define the signed placement error Δ(E)=B_z(E)−2T_z(E)Σ_{z<q≤H}1/q. This is an exact decomposition (rational arithmetic possible).

#### PR-095-030 · M
The exact margin identity is T_z−B_z=T_z(1−Σ2/q)−Δ(E). A positive right side suffices for Goldbach.

#### PR-095-031 · M
For each occupied base residue r, at most ⌈n_r/q⌉ of its n_r positions hit a specified tail congruence, giving a valid but often weak absolute prefix error ceiling.

#### PR-095-032 · M
The coarse |Δ|≤2|R_z|·#tail_primes follows by summing the per-residue error bounds; it is not an effective physical lower bound once the wheel outgrows the carrier.

#### PR-095-033 · M
Strict positivity of the full-period ratio does not imply positivity on every subwindow; physical placement needs independent control.

### F — New finite audits and counterexamples

#### PR-095-034 · F
The independent SPF audit examined 11,693 selected even targets through E=1,000,000, including every even E≤20,000.

#### PR-095-035 · F
The SPF audit classified 5,453,398 small-sieve survivor positions with 10,906,796 endpoint factor records.

#### PR-095-036 · F
Every SPF-reconstructed T,G,SS agrees with the original source for every sampled target ≤100,000.

#### PR-095-037 · F
All 11,693 sampled interior targets have T_z>B_z; no counterexample was found in this finite scope.

#### PR-095-038 · F
The smallest observed relative margin (T−B)/T among those targets is 1/9 at E=182.

#### PR-095-039 · F
At E=10,006, the independently recovered interior values are T=195, B=145, D=31, U=114, G=92, SS=11.

#### PR-095-040 · F
At E=100,000 the same values are T=1714, B=1363, D=310, U=1053, G=808, SS=147.

#### PR-095-041 · F
At E=1,000,000 they are T=12837, B=11224, D=2177, U=9047, G=5398, SS=1608.

#### PR-095-042 · F
All 99,996 original cube-depth total/interior source records satisfy T=G+C and T−U=G−SS.

#### PR-095-043 · F
All 28,872 original proxy target records satisfy U=C+SS and T−U=G−SS.

#### PR-095-044 · F
All 99,996 historical total/interior records satisfy the finite inequality 4U≤3T; this is not an all-target proof.

#### PR-095-045 · F
The CRT period-plus-physical-prefix implementation reproduces direct modular enumeration on 664 targets from E=6 through 1332.

#### PR-095-046 · F
For E=50 and the midpoint-only subwindow a=25, T=1 but B=2, so the physical restricted margin equals −1.

#### PR-095-047 · F
For that same E=50, the full combined 30-position wheel contains 5 admissible residues and exactly 2 raw q=5 incidences, giving full-period margin +3.

#### PR-095-048 · F
At E=1,000,000, z=100 and the small-sieve primorial has 37 decimal digits, far longer than the 499,900-position interior span.

#### PR-095-049 · F
For E=10,000,000, the previous independent CRT audit has T=95,188, B=83,036, and margin 12,152 on the interior carrier.

#### PR-095-050 · F
At E=1,000,000, idealized prime-reciprocal margin ≈2689.02 and signed physical discrepancy ≈1076.02 yield actual margin 1613.

#### PR-095-051 · F
At E=10,000,000, idealized margin ≈19894.96 and signed physical discrepancy ≈7742.96 yield actual margin 12,152.

#### PR-095-052 · F
The test hypothesis Δ/T≤0.10 is false on the finite sample: at E=3074 the observed normalized discrepancy is ≈0.158185.

#### PR-095-053 · F
For sample targets E≥100,000, the largest observed normalized Δ/T is ≈0.097546 at E=480,002; this is only a finite observation.

### R — Formalization and decision handoff

#### PR-095-054 · R
Formalize base-wheel residue membership and its full-period count separately from the finite physical interval transfer.

#### PR-095-055 · R
Define prime tail q-incidences by proper divisibility, including the p=q self-divisor exclusion and distinct left/right endpoint charges.

#### PR-095-056 · R
Construct signed prefix error Δ using exact rational prime reciprocals and integer CRT hit counts, not floating heuristics.

#### PR-095-057 · R
A sufficient all-target closure package is Σ_{z<q≤H}2/q<1 together with Δ<T_z(1−Σ2/q) on every admissible even E.

#### PR-095-058 · R
Alternatively, prove T_z>B_z−D_z from exact same-endpoint overlap cancellation; it is a weaker requirement than T_z>B_z.

#### PR-095-059 · R
No universal positivity theorem, Lean kernel build, or proof of the Goldbach conjecture is asserted by this finite batch.

## Next batch (096)

Use exact CRT progressions to formulate **nontrivial placement-sensitive cancellation** on the physical prefix, preferably avoiding enumeration of all primorial classes once P_z>E/2. Test any proposed uniform discrepancy ceiling against E=98,182,3074 and the narrow E=50 midpoint counterexample. Avoid treating the numerical high-target tail ratios as a theorem or misidentifying a large semiprime cofactor with an allowed q≤H owner generator.

# 5UP — Ptolemy's Harmonic Shadow v2

Additive research following Polygonal Harmonic Shadow v1. No kernel changes or Lean build. Scope: exact rational chord geometry, directed source-depth transport, and complementary ordered gap-energy certificates. This is not a proof of J1 or Legendre G6.

## 1. Historical and project grounding

Ptolemy's Almagest I.10 derives cyclic chord identities; his Harmonics studies interval ratios and tests them against observation. These are two distinct inspirations, not claims that Ptolemy considered prime distribution. References: Andrew Barker, Oxford Classical Dictionary, https://doi.org/10.1093/acrefore/9780199381135.013.7294 ; Ptolemy theorem and Pythagorean rectangle special case, https://mathworld.wolfram.com/PtolemysTheorem.html ; Barker, *Scientific Method in Ptolemy's Harmonics*, https://doi.org/10.1017/CBO9780511481765.008 .

The existing `Goldbach/CayleyTrianglesPyelotomy.lean` source was reviewed locally, including `pyelotomyOddCofactorWedge`, `upper_composite_lpf_maps_into_pyelotomyWedge` and `cayley_retained_source_tangent_and_mod12_radius_classes`. The prior current-kernel review identified `DualCayleyEndpointDecoder.lean`, `BurauAnchoredSemiprimeExclusion.lean`, `FactorialCosetOMCRatchet.lean`, `OffsetTimingReciprocalWave.lean` and canonical FTDM/Burau producers. Reconcile exact current statements before Lean installation. The original harmonic_shadow.py is copied verbatim into this package for identical carrier generation and baseline results.

## 2. Two harmonic meanings; exact ratio and chord laws

For a=M-r, b=M+r, 0<=r<M, E=2M, let A=ab=M²-r², D=2Mr, H=M²+r². Then A²+D²=H², H±D=(M±r)². The arithmetic mean is M, the geometric mean squared is A, the harmonic mean is h=ab/M. Thus M-h=r²/M and h/M=1-(r/M)². With ratio b/a=w, r/M=(w-1)/(w+1) and h/M=4w/(1+w)². These exact ratios support the existing Cayley coordinates; no conjecture about special consonant ratios attracting primes is made.

Define rational unit-circle point z_M(r)=(A+iD)/H. Signed radii -M<=r<=M trace a semicircle, nonnegative radii a quarter-circle. For arbitrary positive M_i and r_i in [-M_i,M_i], let H_i=M_i²+r_i² and D_ij=M_i*r_j-M_j*r_i. The squared chord equals 4 D_ij²/(H_i H_j). For fixed M this is 4M²(s-r)²/[(M²+r²)(M²+s²)]. For four ordered slopes r_i/M_i, the signed determinants satisfy the Plücker relation D_13 D_24=D_12 D_34+D_14 D_23. The common positive denominator cancels from Ptolemy's chord equality. Thus the identity preserves actual quotient coordinates and is also valid across MUR lags. At fixed M it is an algebraic separation identity, not an independent obstruction constraint. Cross ratios of the chords likewise reduce to products of slope differences. Do not use Ptolemy equality as a standalone proof of new primality information.

## 3. Exact insertion drop and complementary geometry

For -M<=a<b<c<=M (here a,b,c are radii), let C(x,y)=|z_M(y)-z_M(x)|². Direct clearing of positive denominators yields:

C(a,c)-C(a,b)-C(b,c) = 8M² (b-a)(c-b)(M²+ac)/(H_a H_b H_c) >=0.

This is a rational refinement theorem, no transcendental functions or floating point needed. It works on the full signed semicircle and is reflection invariant. Compare v1 harmonic edge energy (b-a)²[4M²+(a+b)²] to the new circle energy; after normalization by their values at zero radius, equal gaps in the nonnegative radial interval have increasing v1 weight and decreasing circle weight. Hence they resolve different gap orderings. For order k define C_k=|z_M(y)^k-z_M(x)^k|². If the actual unwrapped image arc span of the whole cell is <=pi, adjacent chord dot products are nonnegative (angle between two adjacent chord directions is half the combined arc). Insertion cannot increase total energy. Use dyadic order 1,2,4,8,16,32: base nonnegative radial cell arc <=pi/2; double only when the already-guarded arc's cosine is >=0. The exact numerator recurrence (u,v,D)->(u²-v²,2uv,D²) for z_b*conj(z_a) checks this without angles. Do not replace the guard with cosine alone for arbitrary unvalidated order. E.g. on [0,M], order 4 maps both endpoints to 1, so insertion of a nontrivial interior point increases energy: the unguarded statement is false.

For anchored ordered carrier R and covering catalog S on the identical physical cell, E_k(T)=sum C_k over adjacent edges. If R subset S, E_k(R)>=E_k(S). A positive deficit E_k(S)-E_k(R) certifies R\S nonempty. Shared sentinels do not count. The same Cauchy gap-insertion cardinality floor from v1 applies on guarded charts; the v2 program tests only Boolean positivity in cells with entire v1 portfolio zero. The circle curvature can sharpen a single insertion bound: for squared chord c in [0,4], the two new chord squares sum to at least 4-2sqrt(4-c), by the triangle inequality for the endpoint sum and Cauchy. Thus the maximum loss is <= c-4+2sqrt(4-c) <= c/2-c²/32 (use the elementary upper Taylor inequality sqrt(1-x)<=1-x/2-x²/8 for x in [0,1], or square its nonnegative right side). This is a proposed rational improvement for a future multi-insertion budget; it is not used in the reported counts.

## 4. Exact harmonic prime-depth and common-lag compatibility

If q is an odd prime, q does not divide M, and q divides a or b, then the other endpoint is a q-unit. D and H are q-units, and z_M(r) is well-defined modulo every q^e. Upper strike b=M+r gives r/M=-1 and z=-i mod q; lower strike gives +i. At the threshold q^e the equivalence r/M=±1 modulo q^e is exact with the correct arm sign. The coordinate H±D recovers twice the endpoint valuation. In primitive endpoint-hit cases, the base real numerator A has valuation exactly that of the struck endpoint. For harmonic power k=2^j, j>=1, the integer imaginary numerator S_k obeys v_q(S_k)=v_q(A) because S_2=2AD and each subsequent real numerator is a q-unit. This is checked in the executable for p=5..19, M<100, k=2..32. The even harmonic loses the sign/arm distinction and can have other zero phases; retain original A,D,H and source identity. This is a depth-preserving implication on the guarded hit, not a reverse primality test.

For two physical MUR states (M_i,r_i),(M_j,r_j), sigma_i,sigma_j in {+1,-1}, suppose q^e divides M_i+sigma_i*r_i and q does not divide either midpoint. Then q^e divides M_j+sigma_j*r_j iff q^e divides sigma_j*M_i*r_j-sigma_i*M_j*r_i, by subtracting the two cross-products. Same-arm repeat is the determinant; opposite-arm repeat uses the sum. This is a quotient-preserving Ptolemy chord congruence. For a fixed retained donor a, r_i=M_i-a, determinant=a*(M_j-M_i). This reproduces native owner return restrictions; no new release theorem follows from it alone. Generalize with valuation of the midpoint if q divides it, do not invert then. Require proper-square onset and disjoint LPF selection separately. Combine this compatibility with source-resolved physical catalog and exact permitted lag, not a naked CRT.

## 5. Finite comparison (actual results)

360 targets, same v1 midpoint ranges 300..359,1000..1059,3000..3059,10000..10059,30000..30059,100000..100059; same 4/16/64 disjoint strict-interior spatial tile partitions and legal mod-12 rails. 55,210 total nonempty cell records regenerated, 2,220 had zero in the complete v1 portfolio (count, max gap, linear, pentagonal, harmonic insertion floors). The circle study revisits exactly these 2,220, not all other cells; no claim about improvement to nonzero floors. The carrier is the same screened Burau rough-semiprime geometry as v1, not the actual recycled J1 domain. Complete catalog uses generated lower-bank primes and all applicable rough semiprimes; no upper prime bitmap used in choosing certificates. Audit independently reconstructs upper prime bitmap after selection and checks R\S and floor. 27,333 algebra checks passed; every one of 2,220 candidate records passed audit. Prospective-only replay matched all 2,220 non-audit columns exactly.

Three additional cells (three distinct targets) were certified, all on the 64-cell partition and fundamental circle harmonic order 1. Higher orders supplied no additional zero-cell rescues. Orders 1,2,4 tested on 2,220 cells each, order 8 on 2,208, order 16 on 2,187, order 32 on 2,059. Every one of the three rescued cells positive for all six orders. No inference of general superiority of higher harmonic powers. These are local certificates only; all tested even targets already had broad-carrier certificates. No claim of new Goldbach target coverage.

| E | upper rail | radius cell | R | S | certified witness |
|---:|---:|---|---|---|---|
| 6054 | 11 | (2126,2174) | {2144} | {2156} | 883+5171 |
| 6098 | 1 | (2808,2856) | {2820} | {2844} | 229+5869 |
| 20004 | 7 | (4531,4687) | {4561} | {4657} | 5441+14563 |

Example 6054: anchored R gaps [18,30] and S gaps [30,18]; counts and max gaps tie; ordinary total energy 1224 each. V1 outer-weighted energies do not certify. Circle energies approximately 0.00023568083838880184 and 0.000236460462904999 respectively. Exact positive deficit 225239272251680189952/288907374732578421868480445. This complements the v1 E04 example 20068 where the increasing radial weight was useful. All comparisons are exact fractions, the printed decimals only for interpretation.

## 6. Newton transport and proof integration

For two fixed lower donors a_i,a_j, r_i=M-a_i and r_j=M-a_j, their normalized squared chord is 4M²(a_i-a_j)²/[(2M²-2Ma_i+a_i²)(2M²-2Ma_j+a_j²)]. This is rational in M, not a terminating polynomial. Retain v1's terminating quadratic interior energy separately. On a branch with fixed membership/order and affine MUR coordinates, numerator/denominator products are polynomials with strictly positive denominators. Bound their ratio or clear denominators before using exact Newton differences or polynomial interval bounds; degree grows with carrier length/harmonic order. Do not assume a small common terminating order for the rational total. Use polynomial transport on fixed-event branches, with exact clipping, activation, and entry/exit corrections; no controlled refinement theorem is proved here.

Priority: use same-arm and cross-arm Ptolemy determinant relation as compatibility input to the existing owner/depth timing ledger; formalize rational chord insertion identity by clearing denominators into integer arithmetic; compare complementary circle and v1 energy on identical clipped carriers; test lower energy bound on an independently constructed obstruction overcatalog, ideally avoid having to materialize the full catalog. A valid catalog is not automatically obtained by summing independent owner upper bounds; it must cover actual obstructions and be physically ordered. Existing Burau gate may consume only specific max-gap or ordinary energy inequalities: use an adapter to its existing Goldbach capstone, not falsely assert that the new energy is the old gate. Preserve all six coupling margins, actual growing J1 frame, exact LPF/GPF, both RSC chains, full square horizon and LAW-5. For Legendre, the chord criterion transfers to any justified ordered carrier with common anchors; a uniformly positive margin remains open. No kernel compilation is claimed.

## 7. Reproduction

Python standard library, run from this directory:

```
python3 ptolemy_shadow.py --audit --out results
python3 ptolemy_shadow.py --out prospective
```

Source copies v1 carrier exactly. Output CSV records all previously-zero cells, tested orders, first positive order, exact rational deficit for rescue, and optional independent actual survival audit. The audit column is not used in the certificate selection. No dense tensor or large-scale primality sweep is needed. Results are a complement to, not replacement for, the original cardinal, forest, cofactor and harmonic certificates.


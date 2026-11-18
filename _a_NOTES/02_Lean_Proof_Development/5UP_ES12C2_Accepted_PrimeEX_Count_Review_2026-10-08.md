# ES12C2 accepted checkpoint and PrimeEX finite-count review

Date: 2026-10-08, America/Phoenix. Accepted build: 2026-10-09 04:30:08 UTC.

ES12C2 v0.12.2 is accepted against the supplied kernel. The proposed fixed-depth
and exponent-signature counts are correct. They give exact finite populations
for species #8 at every specified depth, and exact value-bounded recurrences
extend the same construction to a numerical cutoff. The most direct ES12C
application is the mixed-semiprime/prime-square source split already exposed
by the accepted cube-cutoff module.

## Accepted formal checkpoint

The three supplied evidence files were checked against the v0.12.2 source and
its complete ordered report list. The independently parsed log agrees with
the supplied summary.

| Check | Result |
| --- | --- |
| Package | `5UP_TrackF_ES12C2_v0_12_2` |
| External Lean source SHA-256 | `527d9d452526bd71a4f401dfa52a534ea2aece57e66826b1d89f81d2358e3450` |
| Prerequisite build | Exit 0; 19.439 seconds |
| ES12C2 compilation | Exit 0; 14.036 seconds |
| Expected / observed reports | 314 / 314, exact names and order |
| Composition | 298 accepted parent + 8 ES12C1 + 8 ES12C2 |
| Foundation profile | Approved `propext`, choice, `Quot.sound` |
| Compiler errors / recovery placeholders | 0 / 0 |
| Preflight / postflight errors | None |
| Peak Lean process-group RSS | 7,452,708,864 bytes |
| Resource termination | None |

The earlier empty-set proof repair is verified by this run. The sixteen
cumulative ES12C1/2 additions now have accepted evidence. Compilation was
external to the kernel; the receipt records `installed: false`. The universal
ES12C capacity construction remains the next theorem target.

## Counts accepted from the main memo

Take the first n primes, with n>=1, and require the terminal prime to be P_n.
Fix multiplicative depth k>=1. These counts concern distinct integer products,
with no magnitude cutoff; unique factorization supplies the product bijection.

| Family | Exact population |
| --- | --- |
| Squarefree depth k | S(n,k) = binom(n-1,k-1) |
| All depth k, repetitions allowed | A(n,k) = binom(n+k-2,k-1) |
| Species #8, k>=4 | R(n,k) = A(n,k)-S(n,k) |
| Species #5, signature (2,1) | 2(n-1), split into two n-1 orientations |
| Signature lambda with d positive parts | binom(n-1,d-1) * d! / product_a(m_a!) |

Here m_a is the multiplicity of exponent a in lambda, and binom(u,v)=0 when
v>u. The signature is nonempty, and all its parts are positive. Fixing d bases
including P_n gives a finite multiset-permutation count; assigning the same
exponent to indistinguishable positions introduces no additional products.

For n=1, species #5 has zero members. Species #8 has exactly one member at
every k>=4: 2^k. This agrees with the installed
`NamedArithmeticSpecies.higherRepeatedPrimeComplex` predicate. Preserve this
taxonomy; pure powers k>=4 already belong to #8.

The canonical parent remains Z(N)=N/LPF(N). Its inverse children are A*q for
prime q<=LPF(A), and the squarefree branch additionally requires an already
squarefree A and q<LPF(A). This produces one path per integer product.
P_n labels the terminal-prime family; it does not replace the Z parent.

## Refinements to the two notes

1. **Species #8 generating series.** The main memo's F_n(t)-S_n(t) includes
   repeated-prime populations at depths 2 and 3. Their counts are respectively
   1 and 2n-1. A generating series specifically for the installed #8 is

   G8_n(t) = t/(1-t)^n - t(1+t)^(n-1) - t^2 - (2n-1)t^3.

   The existing fixed-depth formula R(n,k), k>=4, needs no correction. For
   n=1, this series reduces to t^4/(1-t).

2. **Root/leaf vocabulary follows the chosen orientation.** Under the memo's
   parent map N -> Z(N), stopping at primes makes the prime the root of the
   inverse child-generation tree. Under an ordinary factor tree drawn from N
   downward, prime factors are leaves. Therefore the additional note's request
   to always replace “root” by “leaf” is stronger than necessary. Use
   “terminal prime” in the API, and explicitly define parent/child directions.

3. **PrimeEX itself needs no recursion.** Its four fields are two ordinary
   quotient/remainder steps. A new recursive depth extractor would need a
   decreasing argument; when its recursive branch has r=er=0, positive N and
   p>=2 imply 0<eQ<N. The current source already defines
   `nativeExponentValue N p := padicValNat p N` and certifies supported primes
   through `nativeExponentValue_exact` and `HasExactScaleDepth`. Prefer an
   equivalence adapter to that existing semantics before adding a second
   executable depth implementation.

4. **Zero arithmetic in the additional note needs correction.** In Lean's Nat,
   N/0=0, but N%0=N. The [official Lean natural-number reference](https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers/)
   specifies both behaviors. Use p>=2 for the intended quotient-window
   theorems. Raw PrimeEX can be defined at N=0; the maximal divisibility-depth
   specification needs N>0 or an explicit exceptional-value policy.

5. **Separate algebra from prime valuation.** Reconstruction and base-square
   divisibility work for every base B>=2. Prime-specific valuation and species
   results require primality. Composite-base depth is valid but generally
   nonadditive: v_6(2)=v_6(3)=0 while v_6(2*3)=1. Explicit prime hypotheses or
   a typed prime wrapper can guard those theorems without restricting all
   quotient/remainder algebra to primes.

6. **Density and edge-case refinements are sound.** The additional note is
   right to call 1-8/pi^2 a proportion relative to odd integers, and to record
   the n=1 species #5 case. Density estimates and exact finite populations
   should retain their separate theorem contracts.

7. **Refresh the status paragraph.** The main memo's historical ES12C1-pending
   statement is superseded by the accepted cumulative 314-report build above.
   The proposed PrimeEX and counting identities remain new formalization goals.

## Exact value-bounded recurrences for every species

The numerical truncation in CNT-3 has an exact recurrence. Let F(j,k,H) count
products of total multiplicity k using the first j primes, with product<=H.
Let Q(j,k,H) count the squarefree subfamily. The empty product is 1.

For H<1, both counts are zero. For H>=1 and k=0, both counts are one.
For j=0 and k>0, both counts are zero. For j,k>=1:

F(j,k,H) = F(j-1,k,H) + F(j,k-1,floor(H/P_j)).

Q(j,k,H) = Q(j-1,k,H) + Q(j-1,k-1,floor(H/P_j)).

Proof: partition by whether P_j occurs. In the second branch remove one P_j.
Repeated products may still contain P_j; squarefree products may not. Both
branches are disjoint and recoverable by multiplication, so every product is
counted once. Induction on j+k suffices for the depth recurrences.

Rooted bounded populations are consequently:

A_H(n,k) = F(n,k-1,floor(H/P_n)),

S_H(n,k) = Q(n-1,k-1,floor(H/P_n)),

R_H(n,k) = A_H(n,k)-S_H(n,k), for k>=4.

The complete bounded species #8 population at this root is the finite sum
of R_H(n,k) over 4<=k<=floor(log_2(H)), with zero population when H<2.
The same finite depth bound aggregates bounded species #7. For comparison,
its unrestricted squarefree population at a fixed root is already finite:
2^(n-1)-1-(n-1)-binom(n-1,2).

These are exact counts for all eight species once signatures are retained.
There is also a finite signature-specific recurrence. Let T(j,lambda,H) count
products on the first j primes with exponent multiset lambda. Set T=0 for H<1,
T(j,empty,H)=1 for H>=1, and T(0,nonempty,H)=0. Then

T(j,lambda,H) = T(j-1,lambda,H)
  + sum_{e in distinct(lambda)} T(j-1,lambda minus one e,floor(H/P_j^e)).

C_H(n,lambda) = sum_{e in distinct(lambda)}
  T(n-1,lambda minus one e,floor(H/P_n^e)).

Choose each distinct exponent value once; multiplying a term by m_e would
double-count equal exponent assignments. Partitioning by the actual exponent
of P_j proves the identity. These are derived arithmetic identities and
candidate Lean theorem contracts, with finite controls recorded below.

At root 7 and depth 3:

| Population | No value cutoff | Value<=100 |
| --- | ---: | ---: |
| Squarefree, species #4 | 3 | 2: 42,70 |
| Squarelike, species #5 | 6 | 3: 28,63,98 |
| Cube, species #6 | 1 | 0 |
| Total | 10 | 5 |

For unrestricted odd products with terminal P_n, n>=2, exclude 2 from the
available bases. The corresponding formulas become A_odd(n,k)=binom(n+k-3,k-1),
S_odd(n,k)=binom(n-2,k-1), and
C_odd(n,lambda)=binom(n-2,d-1)*d!/product(m_a!). Value-bounded versions use the
same recurrences with the permitted prime list. Retain source 2 explicitly
where the accepted prime-lower-source domain includes it.

## Direct application to the current ES12C estimate

The accepted theorem
`retained_composite_source_semiprime_above_witness_cutoff` already states that,
under its cube cutoff and support hypotheses, a retained composite source
s=2M-q*r has ordered prime factors a<=b with a>N and a>B. The wheel's physical
interval also gives 2<=s<=M. Set K=max(N,B). Then s=a*b with K<a<=b.
The standard research cutoff has N>=2.

This exact reduction directs the immediate source-slack work to species #2
and #3. Higher repeated species remain useful for the broader endpoint/owner
partition; in this cube-safe retained-source subproblem, the accepted
semiprime reduction has already eliminated depth>=3.

For any K,H>=0, let pi(x) count primes<=x. The complete possible source
populations have elementary exact formulas:

Mixed(K,H) = sum_{prime a, K<a<=floor(sqrt(H))}
  (pi(floor(H/a))-pi(a)),

Square(K,H) = max(0, pi(floor(sqrt(H)))-pi(K)).

Mixed products use a<b; squares use a=b. Unique factorization makes these
families disjoint. These counts supply a value-bounded ambient family for the
retained source cells at H=M. Physical cells must also retain the target
equation a*b+q*r=2M, the owner-stage bounds, source-clear predicates, and the
configured proper-factor witnesses. Magnitude alone is one stage of that
construction.

The existing residual ledger separates nonresonant mixed sources,
nonresonant square sources, and resonant capped phantom slots. Apply new
cardinality results after that cap is accounted for. Preserve the current
independently defined capacity; use actual owner/Goldbach counts as diagnostics
when auditing candidate estimates.

Recommended next proof units:

1. Add PrimeEX reconstruction, square divisibility, and native-depth adapter
   lemmas with explicit positive-input/prime hypotheses where needed.
2. Define bounded product/signature cells using existing native ES profiles;
   prove the finite recurrences by disjoint bijections.
3. Formalize the bounded mixed/square source split above the existing
   witness frontier, then intersect it with the reflected owner cells.
4. Derive independent lower estimates for `baseSafeSources` and upper
   estimates for the normalized capped capacity. Construct L,U with
   L<=card(baseSafeSources), card(freshTailBlocked)<=U, and U<L for every M>=3,
   and pass those certificates to accepted ES12B.

Depth counting can proceed with the existing signatures while PrimeEX is
added as an adapter. There is no need to defer bounded counting until an
entirely new exponent implementation is available.

## Finite verification and reproducibility

An independent trial-division audit and canonical Z-child enumeration passed:

| Control | Cases |
| --- | ---: |
| Root/depth identities, n=1..8 and k=1..8 | 64 |
| Feasible root/signature identities | 377 |
| Canonical tree nodes, no duplicate children | 12,869 |
| PrimeEX, bases 2..19 and integers 1..1000 | 18,000 |
| Composite greatest-proper-parent and terminal-prime checks through 20,000 | 17,737 |
| Bounded root/depth recurrences, 18 cutoffs through 2,000 | 1,152 |
| Bounded root/signature recurrences | 6,786 |
| Exact mixed/square semiprime formulas | 144 |

The audit reproduces the original memo's 64, 377, and 18,000 case totals, and
extends them to the proposed bounded identities. All controls completed in
under one second. `audit_counts.py` uses Python's standard library and writes
`COUNT_REVIEW_VALIDATION.json`:

```bash
python3 audit_counts.py
```

The accepted Lean gate and these arithmetic controls have separate provenance.
The new counting formulas are formalization targets with explicit bijection
arguments; they have not been added to the accepted Lean source in this review.

## Sources reviewed

- Supplied `TrackF_ES12C2_build(2).log`, `TrackF_ES12C2_prerequisites(2).log`, and
  `TrackF_ES12C2_summary(2).json`, copied verbatim to `accepted-evidence/`.
- Supplied `5UP_ES_PrimeEX_Arithmetic_Species_Developer_Recommendations_2026-10-08(2).md`.
- Supplied `PrimeEX_Additional_recommendations(1).md`.
- Exact accepted ES12C2 v0.12.2 source and manifest; reviewed Oct8 ES12A source,
  `TrackC_SourceOvercountDecomposition`, `TrackC_FiniteWheelCapacity`,
  `TrackC_ResidualSlackDecomposition`, and `MURZeroFiberBaseSafeCapacity`.
- Official Lean natural-number documentation for Nat division/modulo at zero.

The supplied recommendations were reviewed in full. Their linked historical
sources were not re-fetched for this review; current source bytes and current
build evidence govern the implementation assessment.

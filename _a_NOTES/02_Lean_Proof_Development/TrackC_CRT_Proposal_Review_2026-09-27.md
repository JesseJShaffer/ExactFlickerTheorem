# Track C: review of the proposed physical CRT capacity bridge

## Checked kernel status

The uploaded v4 manifest reports successful builds of the staged base,
first-owner, semiprime, and canonical-owner modules. The three new canonical
theorems report only `propext`, `choice`, and `Quot.sound`. The unchanged
installed baseline has the same SHA-256 before and after the run.

The current Track C exact identity is

\[
 |A|=|G|+|F|,\qquad |F|=T_1-T_2,
\]

where `A` is the base-safe physical prime-source set, `G` the Goldbach set,
and `F` the fresh tail losses. Below \(2M<(N+1)^3\), each member of `F` has
exactly two prime factors in its complement, counted with multiplicity.
The canonical LPF and GPF are therefore available for a disjoint fiber count.

## Checks on the proposed Track B snippet

1. A CRT orbit made from the primes through a bound has a **primorial** period,
   while the factorial is a larger, compatible anchor period. Factorial
   growth alone gives no strict capacity inequality in a physical interval.
2. When an orbit period exceeds \(M\), the complete-block multiplier becomes
   zero. The entire local question is then in the remainder block. A large
   modulus supplies no upper bound on the number of hits in that block.
3. The Python `ray_cardinality = M // primorial_N` counts at most the points
   on one unshifted ray. It is not the cardinality of the physical canonical
   ray population or of all base-safe prime sources. For the code's own
   \(M=10^{10}\), \(N=\lfloor\sqrt{2M}\rfloor//2=70710\). Since
   \(31\#=200560490130>M\) and \(N\ge31\), its `ray_cardinality` is **zero**.
   Thus its claimed `Total_Capacity < Ray_Cardinality` is false there for
   every nonnegative capacity value.
4. `sum(period // p)` and `sum(partial_phase // p)` omit the wheel acceptance
   predicate, actual residue phases, prime-source restriction, endpoint
   corrections, and overlap of hits. A shifted physical interval also needs
   the correct starting phase. These expressions are not certified exact
   instantiations of `residuePredicateCount`.
5. The supplied Lean `firstMoment_le` field contains `sorry`, and no proof of
   `capacity_lt_ray` is given. A finite Python sweep cannot fill either field
   in the kernel. The named Track B source files were not present in the
   uploaded Track C source set, so the proposed constructor and identifiers
   cannot yet be checked against their declarations.

## Useful part of the added research material

The discussion of overlap removal correctly points toward **disjoint LPF
or GPF owner slices** as a way to avoid counting one composite several times.
The supplied PDFs also contain empirical and proposed density conclusions;
their strict global inequalities need separate proofs. Track C already has
the exact `T₁−T₂` overlap correction and canonical two-prime complements.

The next Lean module, `TrackC_GPFFiberCount_2026-09-27.lean`, makes the
GPF reindex explicit:

\[
 |F|=\sum_{\substack{r\text{ prime}\\N<r\le 2M}}
       |\{p\in F:\operatorname{GPF}(2M-p)=r\}|.
\]

Consequently, an empty Goldbach set forces this same sum to equal \(|A|\).
The arithmetic target is a **strict physical placement bound** on these
filtered fibers for a suitable cutoff, or a sharper bound with the existing
`T₂` correction. A bound derived only from complete CRT periods does not
control an arbitrary short physical window.

# Track C: full semiprime owner bridge, including the square

The user's stage convention is **largest prime factor**. For the nth prime `Pₙ`, the unrestricted semiprimes with largest factor `Pₙ` are

```text
Pₙ·p₁, Pₙ·p₂, …, Pₙ·pₙ₋₁, Pₙ².
```

There are exactly **n** distinct products. The earlier `n−1` count is only the distinct-factor subset; the square is a genuine semiprime and has its own slot.

## Stronger kernel bridge

Let `E=2M`, `M≥3`, and choose `N` with `E<(N+1)^3`. In the current kernel, `A=baseSafeSources M N` consists of prime sources `[2,M]` avoiding every active base zero fiber. `F=freshTailBlocked M N` is the subset of A with a composite complement struck by an active tail prime.

**Claim to formalize:** Every `p∈F` has `E-p=q*r` for primes `N<q≤r`, with `q≤sqrt(E)`. To see this, every prime factor of `E-p` exceeds N, since a smaller factor would be active and would block p at the base. Three prime factors, counted with multiplicity, would have product at least `(N+1)^3>E-p`. Since `p∈F`, the complement is composite. It therefore has exactly two prime factors counted with multiplicity.

This extends the previous two-distinct-hit lemma: **all** fresh tail losses are semiprime complements, including `q²` and products `q*r` where the larger factor is above `sqrt(E)`.

The exact physical owner formula is

```text
F.card = # { (q,r) : q,r prime, N<q≤r, q≤sqrt(E),
                     M≤q*r≤E-2, Prime(E-q*r) }.
```

The largest factor r uniquely owns the semiprime stage; the least factor q is the first obstruction owner. The physical and primality predicates filter the unrestricted `n` products at each stage. The diagonal `q=r` belongs to F but yields only **one distinct tail fiber hit**. The pairwise overlap `T₂` is precisely the subfamily with `q<r≤sqrt(E)`. Products with `r>sqrt(E)` also contribute one hit. Thus the already compiled identity `F.card=T₁−T₂` agrees with the owner count, but the owner classification itself still needs a Lean proof.

## Audit

The versioned `trackc_semiprime_owner_audit_v2_2026-09-27.py` independently counts F and T₂ by factoring complements of prime sources and by enumerating `(q,r)` stage owners, **including `q=r`**. It logs `unrestricted_n`, tail-eligible factors, physical slots, prime-source slots, diagonal slots, and double-hit slots for each stage.

Self-tests passed at `M=13,34,1000`. A local run over 998 midpoints `M=3..1000` completed with zero owner mismatches. Some check rows:

| M | N | A | F | T₁ | T₂ | square sources | pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 2 | 5 | 2 | 3 | 1 | 0 | 3 |
| 34 | 4 | 5 | 3 | 3 | 0 | 1 | 2 |
| 1000 | 12 | 63 | 26 | 29 | 3 | 2 | 37 |

At `M=1000`, the 25 largest-factor stages with any physical integer slots have 600 unrestricted stage products in aggregate; after the tail and physical filters there are 74 integer slots, and 26 of their complements produce prime sources. The stage count is useful for a structured upper envelope, but the raw `n` inventory alone is too large to establish `F.card<A.card` here. An independent, phase-sensitive bound on prime sources within those slots remains the research obligation.

## Run on the isolated Track C checkout

```bash
python3 trackc_semiprime_owner_audit_v2_2026-09-27.py --self-test
python3 trackc_semiprime_owner_audit_v2_2026-09-27.py \
  --start 3 --stop 10000 --max-seconds 570 \
  --output-dir trackc_owner_runs --run-id full-owner-3-10000-v2
```

The script writes a manifest, progress log, midpoint CSV, owner-stage CSV, and summary. At `stop=10000`, the SPF array uses about 0.08 MB plus Python overhead. The output is a finite check; the next Lean task is the classification `p∈F ↔ ∃! q≤r, E-p=q*r` with the stated prime, cutoff, and physical filters, followed by the owner-cardinality identity.

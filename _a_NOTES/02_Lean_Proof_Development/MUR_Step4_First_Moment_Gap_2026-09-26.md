# Step 4: what the filtered first-moment gap actually requires

Kernel target: `FiberSpace-Sept26_V2`, extending the compiled Step 3
`MURZeroFiberBaseSafeCapacity.lean` in place through a versioned source.

Write

- `A = |baseSafeSources M N|`, the surviving prime-source population after the base fibers;
- `F = |freshTailBlocked M N|`, distinct fresh tail losses;
- `T₁ = freshTailFirstMoment M N`, the sum of filtered tail-fiber sizes;
- `G = |goldbachSet M|`;
- `R = T₁ − F`, the repeated tail-incidence excess.

The compiled Step 2 and Step 3 identities yield, using only natural
number arithmetic,

```text
A = G + F
T₁ = F + R
A + R = G + T₁
T₁ < A  ↔  R < G.
```

The new Lean source states and proves this balance, the strict
equivalence, and the exact fresh-loss criterion `F < A ↔ G > 0`.
It introduces no `sorry`, `admit`, or axiom declarations. It has **not
yet been compiled**; the user's V2 run below is the elaboration check.

Under the existing cube cutoff `2M < (N+1)^3`, the kernel bounds tail
multiplicity at each prime source by two. Hence `R` is exactly the number
of base-safe sources struck by two distinct tail primes. A repeated
factor `q²` gives one distinct zero fiber and contributes no excess.
This interpretation is a mathematical consequence of the bounded
multiplicity; the present Step 4 Lean file formalizes the cardinal
balance, while a later module can identify `R` with the filtered
second intersection sum explicitly.

## Why this changes the estimate strategy

The first-moment sufficient condition is **stronger** than merely finding
a Goldbach pair: it requires more pairs than sources with repeated tail
hits. The finite audit through `M=10000` found that stronger condition
true in every one of 9,998 tested cases, but that cannot supply its
uniform proof. The exact distinct-loss route retains the second-order
correction `R`, while a first-moment route must directly control it.

| `M` | `A` | `T₁` | `G` | `R` | `A−T₁ = G−R` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 5 | 3 | 3 | 1 | 2 |
| 34 | 5 | 3 | 2 | 0 | 2 |
| 1000 | 63 | 29 | 37 | 3 | 34 |
| 6000 | 480 | 213 | 302 | 35 | 267 |

The audit ledger had zero failures of `A−T₁=G−R` and no failure of
`T₁<A` over `M=3..10000`. Its largest `R/G` ratio was `1/3` at
`M=13`; this is a finite observation only.

## Run the Step 4 kernel check

Keep the Lean source and runner together, then run against the local V2
checkout (here installed at `~/Fork/FiberSpaceA`):

```bash
bash run_mur_step4_gap_balance_2026-09-26.sh ~/Fork/FiberSpaceA
```

The runner backs up the existing Step 3 file, copies the Step 4
extension into `MURZeroFiberBaseSafeCapacity.lean`, invokes `lake lean`,
and records a hash, compiler log, and exit status in `step4_runs`.

## Following Lean module

Define the filtered second intersection sum

```text
T₂(A) = ∑_{q<r, q,r tail} |A ∩ upperZeroFiber(M,q) ∩ upperZeroFiber(M,r)|.
```

Use the existing tail depth-two theorem to prove `R = T₂(A)` and
`F = T₁ − T₂(A)` as an exact signed or balanced natural-cardinality
identity. Then formulate independent lower and upper estimates with
all base-safe prime sources and the actual modular phases retained.
Do not substitute a `1/q` full-integer frequency for a count among
prime sources or infer strictness merely from bounded overlap depth.

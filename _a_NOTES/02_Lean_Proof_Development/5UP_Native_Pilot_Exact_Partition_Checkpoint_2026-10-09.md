# 5UP native pilot: exact paired-species audit and next research gate

Date: 2026-10-09
Kernel reported by pilot: `FiberSpace-Oct8_Combined_v3_C4_ES12A`
API: `murhpc-native-api` v0.2.0, backend `lean`, `native_bounded_research`
Input: `native-pilot-results.json` generated on the user's Dextop04 host

## Research question

Does the existing Lean source population support an **exact paired classification** rather than an exclusion-only sieve? Does the Track C GPF capacity cover the prime-source/composite-complement cells, and can this furnish a rigorous `L - U` lower bound for prime-prime Goldbach pairs?

## Canonical physical population and cells

For a midpoint `M` and even target `E = 2M`, let `H(M,N)` be the finite `TrackC.sourceSmallPrimeClear` lower-source projection returned by `source_prefix_card(M,N)`. For `a` in that actual source population, take `b=2M-a`, with `2 <= a <= M <= b`.

Partition these *retained source pairs* into four disjoint classes:

- **PP:** prime `a`, prime `b` (a Goldbach representation, including a prime diagonal when `a=b`).
- **PC:** prime `a`, composite `b`.
- **CP:** composite `a`, prime `b`.
- **CC:** composite `a`, composite `b`.

Exact combinatorial identities from these cell definitions:

`H = PP + PC + CP + CC` and `L = PP + PC`, where `L` is the prime-source count in this same finite population. Hence `PP = L - PC`.

These set-partition identities are mathematical tautologies after the cells are defined; connecting `PC` to the **existing canonical Track C owner objects** is a separate Lean proof task.

## Seven-case observations

The attached pilot produced native `source_prefix_card`, `source_species_counts` and `trackc_capacity` results. A separate local diagnostic classified both endpoints with an independent primality reference to interpret those native rows; it did **not** replace native Lean research arithmetic.

| M | H | L | PP | PC | CP | CC | U | Actual GPF owner | L-U |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 3 | 3 | 2 | 1 | 0 | 0 | 1 | 1 | 2 |
| 25 | 5 | 4 | 4 | 0 | 0 | 1 | 1 | 0 | 3 |
| 28 | 5 | 4 | 3 | 1 | 1 | 0 | 1 | 1 | 3 |
| 42 | 13 | 11 | 8 | 3 | 1 | 1 | 4 | 3 | 7 |
| 49 | 9 | 7 | 3 | 4 | 1 | 1 | 5 | 4 | 2 |
| 71 | 9 | 9 | 8 | 1 | 0 | 0 | 1 | 1 | 8 |
| 127 | 14 | 12 | 9 | 3 | 1 | 1 | 4 | 3 | 8 |

All seven examples satisfy the **observed** equalities:

- `actual_owner = PC`.
- `U = PC + CC` (for this pilot with cutoff `D=N` and no proper-factor exclusions, `S=[]`).
- Consequently, `U - actual_owner = CC` and `L - U = PP - CC`.
- Native species counts sum to `H`, and the `prime` species count equals `L`.
- Stage retained multipliers `(r,t)` match, without duplication, the finite upper-composite pairs `(a, b)` with `b=r*t` in these seven samples.
- Native signed transfers satisfy `net = rise - fall = change in actual owner` in the six transitions supplied.

Witnesses that explain the **capacity excess** `U - actual_owner = 1` in four pilot cases:

| M | Composite/composite source pair | Relevant Track C stage |
|---:|---|---|
| 25 | `(25,25)` | `r=5, t=5` |
| 42 | `(35,49)` | `r=7, t=7` |
| 49 | `(49,49)` | `r=7, t=7` |
| 127 | `(121,133)` | `r=19, t=7` |

These examples illustrate **species-sensitive overcount**: a stage's capacity entry can correspond to a composite lower source, so not every capacity entry is an owner of a prime source. This is a potential exact accounting correction, not permission to remove composites without showing what they cover.

## Important limitations

- The seven values are finite examples, not universal Lean theorems. The current API says `strict_capacity_proved=false` for every pilot row.
- The native pilot's `ownership_checked=false` means existing paired-family geometric operations do not certify first ownership.
- Track C uses the **GPF** owner convention; do not equate its stage counts with LPF source species without an explicit bridge.
- `U=PC+CC` is **not automatically valid** for other cutoffs, excluded proper factors `S`, or larger windows. The new sweep treats it as a testable hypothesis.
- `external_es12c_imported=false` for the pilot; do not claim an ES12C theorem was integrated.
- `PP` counts unordered prime pairs represented once by `a<=M`; when `M` is prime, the diagonal `M+M` is retained.

## Proof directions (separate from observations)

1. Define a native `sourcePairCell (M N a)` or equivalent four predicates on the canonical `sourceSmallPrimeClear` finite set.
2. Prove those four cells form a disjoint partition, and connect the `L` count to PP+PC using the existing ES12A species correspondence.
3. Prove or refute the exact owner correspondence `actualOwner = PC`, with correct GPF stage coverage, physical inequalities and equality exceptions.
4. Most urgently, prove a **safe coverage inequality** `PC <= factorCappedCapacity` under explicit cutoff, source-domain, resonance and proper-factor hypotheses, even if full `U=PC+CC` fails. Then `PP = L-PC >= L-U`.
5. Study the discrepancy `U-PC` by lower-source species and by resonance. If equality can be proved in a domain, identify the exact CC correction; otherwise obtain a proved nonnegative residual decomposition.
6. Only after step 4, an independently proved all-midpoint inequality `L>U` would imply `PP>0` for that domain. Pilot positivity is not such a proof.

## Next test package

Use `native_partition_sweep_v0_1.py` in the accepted v0.2.0 Python environment. It computes all four cells using **native `arithmetic_signature`** for endpoint classification and requests native `source_prefix_card`, `source_species_counts`, `trackc_capacity`, and `signed_owner_spectrum` at each M. It records exact stage witness comparisons, transfers and counterexamples. It does not use `sympy` or independently implement a prime sieve.

First test:

```bash
python3 native_partition_sweep_v0_1.py ~/Fork/FiberSpaceCombined \
  --m-min 14 --m-max 256 \
  --checkpoint-every 25 \
  --output native-partition-sweep-14-256.json
```

The script preserves partial JSON progress and exits with code 2 when a **tested hypothesis** fails. An inequality failure is evidence to analyze, not an API malfunction. Do not expand to 4096 before reviewing the first discrepancies and the exact physical-domain conventions.

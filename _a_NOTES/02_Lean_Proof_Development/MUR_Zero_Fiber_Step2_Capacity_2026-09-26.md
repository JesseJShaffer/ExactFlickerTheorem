# Step 2: base-safe versus fresh-tail capacity


Target kernel: `FiberSpace-Sept26_V1` with the compiled Step 1 bridge.


For midpoint `M >= 3`, let `S` be the lower-prime sources, `B` the
base zero-fiber union at cutoff `N`, and `T` the tail union. Define


- `A = S \ B`: sources safe from the base fibers;
- `F = A ∩ T`: **fresh** tail obstructions of those sources.


The accompanying Lean module states and proves the exact disjoint partition


```text
A = goldbachSet M ∪ F
|A| = |goldbachSet M| + |F|.
```


Consequently, any independently proved estimates `L <= |A|` and
`|F| <= U` with `U < L` yield a Goldbach pair. The theorem takes these
estimates as hypotheses; it does not claim their uniform proof. A Goldbach
countercase would instead require `|A| = |F|`.


This partition itself needs no cube cutoff. The condition
`2M < (N+1)^3` is needed when using the previously proved exact
tail intersection expression `|T| = T1 - T2`.


## Why the overlap is proof-critical


The raw tail count `T1-T2` includes points already blocked by the base.
The relevant fresh count is `|F| = |T| - |B∩T|`. Dropping that overlap
gives a false strict target.


At `M=34`, `E=68`, and the least valid cube cutoff `N=4`:


| Sources | Base blocked | Base safe | Tail union | Base/tail overlap | Fresh tail | Goldbach pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 6 | 5 | 5 | 2 | 3 | 2 |


Thus `5 > 5` (base safe versus raw tail) fails, while the exact
comparison is `5 > 3`. The two pairs are `7+61` and `31+37`.


The deterministic audit checked all `M=3,...,10000` using the least
`N >= 2` satisfying `2M < (N+1)^3`. Its exact ledger invariants
held in all 9,998 cases; maximum tail-hit multiplicity was 2. The
overlap-free strict target failed in 4,806 cases. These are finite
checks, not an infinite proof.


## Local Lean check


Keep the Step 2 Lean file and shell script together, then run:


```bash
bash run_mur_zero_fiber_step2_2026-09-26.sh /path/to/FiberSpace-Sept26_V1
```


The script installs `MURZeroFiberBaseSafeCapacity.lean`, builds it
alongside both integrated import branches, and records the compiler
output and SHA-256 in a timestamped `step2_runs` directory. It backs
up an existing module of that name.


## Reproduce and extend the finite audit


```bash
python3 audit_mur_base_safe_capacity_step2_2026-09-26.py --self-test
python3 audit_mur_base_safe_capacity_step2_2026-09-26.py \
  --start 3 --stop 10000 --max-seconds 570 \
  --output-dir step2_runs --run-id base-safe-3-10000
```


The audit writes a CSV ledger, progress log, manifest, and summary. The
smallest-prime-factor table uses memory linear in `2*stop`; the
per-target work increases with the number of lower-prime sources.


## Next mathematical obligation


Find a lower certificate for `|A|` from base-safe prime sources and an
upper certificate for `|F|` from tail-owner incidence or CRT capacity,
both defined without using `goldbachSet.card` or the exact surplus
identity as a premise. Establish `U < L` uniformly under a specified
cutoff policy. Testing proposed estimates against the CSV ledger can
reject false bounds before formalization.


## Lean verification, 2026-09-26


The local run `step2-base-safe-20260926T104758Z` completed with
`exit_status=0`. Its installed source SHA-256 is
`ef02e4ff715d3e08f833b7530e1d7bc5da7144ab5b45a3ab43f19460b316bba9`,
which matches the delivered `MURZeroFiberBaseSafeCapacity_Step2_2026-09-26.lean`.
The kernel reports `baseSafe_card_eq_goldbach_add_freshTail` and
`goldbach_nonempty_of_baseSafe_capacity` with only `propext`, `choice`,
and `Quot.sound`. Warnings shown in the build log concern imported modules;
the Step 2 module has no errors. This verifies the exact partition and the
conditional capacity implication. It does not discharge the independent
strict inequality `U < L` for all midpoints.


The separate canonical CRT ray diagnostic also compiled, but a single
selected ray can be empty at a valid cutoff (for example `M=1000`, `N=12`).
Therefore the uniform strict comparison must use a broader population,
such as the complete base-safe prime-source set defined here, with a
noncircular estimate of its fresh tail losses.
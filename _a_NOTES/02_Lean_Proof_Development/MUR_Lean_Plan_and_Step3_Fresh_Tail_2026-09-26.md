# Lean plan from FiberSpace-Sept26_V2

Authoritative kernel: `FiberSpace-Sept26_V2`. Its
`MURZeroFiberBaseSafeCapacity.lean` is byte-for-byte identical to the
Step 2 file whose local `lake lean` run ended with status 0. The V2
`lakefile.toml` lists many default modules but does not list this Step 2
module as a default target; use the explicit module check below.

## Dependency chain

| Stage | Lean statement | Status and purpose |
| --- | --- | --- |
| 1. Physical sets | Zero-fiber survivors coincide with `goldbachSet M`; blocked set is base union tail. | In V2 kernel. |
| 2. Base-safe partition | `|baseSafeSources| = |goldbachSet| + |freshTailBlocked|`. | Step 2 compiled, source hash `ef02e4ff715d3e08f833b7530e1d7bc5da7144ab5b45a3ab43f19460b316bba9`. |
| 3. Filtered first moment | `|freshTailBlocked| ≤ freshTailFirstMoment`, with `freshTailFirstMoment = ∑_{q in tail} |baseSafeSources ∩ upperZeroFiber(q)|`. | Step 3 compiled locally; kernel output reports the usual Lean foundations. |
| 4. Strict estimate | For a chosen cutoff `N(M)`, establish `freshTailFirstMoment M N(M) < |baseSafeSources M N(M)|`, or use the exact filtered second-order correction where necessary. | Open independent mathematical obligation. |
| 5. Countercase closure | Under Goldbach emptiness, Step 2 forces `|baseSafeSources| = |freshTailBlocked|`; Step 3 forces `|baseSafeSources| ≤ freshTailFirstMoment`, contradicting Stage 4. | The conditional implication is in the new Step 3 module. |

## Why the Step 3 population is the right one

The first moment counts incidences `(q,p)` where `q` is an active tail
prime and the **base-safe prime source** `p` lies in its reflected upper
zero fiber. The source restriction matters: counts on all paired odd
integers or the single canonical CRT ray do not measure this set.
One blocked source may have two tail hits, so the first moment is an upper
bound. Under the cube cutoff the source-prime tail depth is at most two;
an exact second-order count is available as a refinement if the first
moment estimate proves too large.

The estimate in Stage 4 must be derived from properties of prime sources
and the modular fibers. The periodic hit rate on all integers does not
automatically give a hit rate on the selected prime sources. Do not use
`goldbachSet.card` or the Step 2 partition to establish this strict
estimate; doing so would restate the desired conclusion.

## First executable step

Keep the versioned Step 3 source and runner together. The runner backs up
the V2 `MURZeroFiberBaseSafeCapacity.lean`, installs its Step 3 extension,
and records a timestamped hash, log, and exit status:

```bash
bash run_mur_step3_fresh_tail_2026-09-26.sh ~/Fork/FiberSpace-Sept26_V2
```

Use the actual local path of the V2 project if it differs. The standalone
Lean file is a complete extension of the compiled Step 2 file, so it
needs no new `lean_lib` entry for this direct `lake lean` check.

## Finite audit

```bash
python3 audit_mur_fresh_tail_step3_2026-09-26.py --self-test
python3 audit_mur_fresh_tail_step3_2026-09-26.py \
  --start 3 --stop 10000 --max-seconds 570 \
  --output-dir step3_runs --run-id fresh-tail-3-10000
```

The audit logs each midpoint, least valid cube cutoff, base-safe count,
fresh tail loss, filtered first moment, overlap redundancy, and pairs.
Its scratch run completed all 9,998 midpoints `M=3..10000` with **zero
failures** of the proposed strict first-moment comparison. The smallest
margin was 1 at `M=3`. These observations test the proposed *stronger*
inequality; they are not its infinite proof.

| `M` | cutoff `N` | base safe | fresh tail | filtered first moment | first-moment margin | pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 2 | 5 | 2 | 3 | 2 | 3 |
| 34 | 4 | 5 | 3 | 3 | 2 | 2 |
| 1000 | 12 | 63 | 26 | 29 | 34 | 37 |

The Python audit and runner passed their local self-test and shell syntax
check. A Lean toolchain is unavailable in this workspace; the logged V2
run below supplies the kernel check.

## Step 3 kernel verification, 2026-09-26

Run `step3-fresh-tail-20260926T110102Z` in `/home/js-one/Fork/FiberSpaceA`
ended with `exit_status=0`. The installed source hash
`7dcd0a25cab8c44b9715782e8da0463040e4d5bc1fb2f902bf9e4292e3061cb8`
matches the delivered Step 3 Lean source. The backup hash
`ef02e4ff715d3e08f833b7530e1d7bc5da7144ab5b45a3ab43f19460b316bba9`
matches the compiled Step 2 source. Lean's `#print axioms` reports both
`freshTailBlocked_card_le_freshTailFirstMoment` and
`goldbach_nonempty_of_freshTailFirstMoment_lt_baseSafe` depending only
on `propext`, `choice`, and `Quot.sound`. Other warnings are in imported
modules. The proved bridge is unconditional; the strict first-moment
estimate is still the premise of the latter theorem.

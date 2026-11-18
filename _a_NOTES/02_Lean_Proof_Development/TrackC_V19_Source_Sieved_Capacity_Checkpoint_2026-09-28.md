# Track C V19: source-sieved prime-cofactor capacity

## Verified input

The user's `trackc-signed-quadratic-v18-20260928T071101Z` manifest reports `signed_quadratic_compile_status=0`; all three printed theorem axiom lists contain only standard `propext`, `choice`, and `Quot.sound` (the first uses just `propext` and `Quot.sound`). The root SHA-256 stayed `8802f3d648a952198985c1be6114b9b0ea6a817871adc8fe292e2facb0f36c3c`.

## New capacity object

V17a counted each fresh loss exactly by a GPF owner `r`, cofactor prime `q`, and prime source `p`:

```text
2*M = p + q*r,  N < q ≤ r.
```

V19 retains the ordered prime cofactors but relaxes the source test. Instead of testing `Nat.Prime p`, it requires only

```text
2 ≤ p ≤ M
∀ prime s ≤ L, s ∣ p → p = s.
```

The `p=s` clause keeps small prime sources. Every actual prime source passes this condition, so the source-sieved ledger `U_L(M,N)` is a genuine, independently specified upper bound for fresh losses. It decreases as `L` increases. The Lean module proves

```text
|freshTailBlocked M N| ≤ U_L(M,N).
```

It also proves the **conditional capacity certificate**

```text
U_L(M,N) < |baseSafeSources M N| → goldbachSet M is nonempty
```

under `3 ≤ M` and `2*M < (N+1)^3`. The right-hand capacity is expressed without a primality test on the reflected source. The base-safe population still consists of prime sources. V19 does not claim the strict premise for all `M`.

## Finite diagnostics and next research question

Small local checks using the same minimal cubic cutoff as the Track C audit found:

- With no source-prime filter, the cofactor-only bound meets the base-safe count at `M=49`: `A=7`, `U_2=7`.
- Filtering through prime `3` first meets the count at `M=2224`: `A=81`, `U_3=81`; later tested rows exceed it.
- The filters through `5`, `7`, and `11` remained strict for `M=3..5000` in this bounded exploration.

These numbers identify which coarse bounds already fail. They do not establish that any fixed or growing choice of `L` works uniformly. The next task is to run the included logged audit farther and examine the first failure or weakest surviving margin. A subsequent proof must bound the physical ordered cofactor count with its source phase restrictions against an independently derived lower bound for `baseSafeSources`.

## Runs

Put the `.lean` and `.sh` files together and compile the module:

```bash
bash run_trackc_source_sieved_v19_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

Run the bounded audit separately:

```bash
python3 trackc_source_sieved_capacity_audit_v1_2026-09-28.py --self-test
python3 trackc_source_sieved_capacity_audit_v1_2026-09-28.py \
  --start 3 --stop 10000 --limits 3,5,7,11 \
  --verify-every 250 --max-seconds 570 \
  --output-dir trackc_source_sieved_runs \
  --run-id source-sieved-3-10000-v1
```

The audit creates `progress.log`, `midpoints.csv`, and `summary.json`, plus `failure.json` on errors. It checks the owner containment at sampled midpoints. The source-sieved count itself does not test whether the reflected source is prime. `bash -n` and the Python self-test pass locally; a runner fixture found moved dependencies correctly with a fake `lake`. The V19 Lean module is **not yet compiled** in this workspace.

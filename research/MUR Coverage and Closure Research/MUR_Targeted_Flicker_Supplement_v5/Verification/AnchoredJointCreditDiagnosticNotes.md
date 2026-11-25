# Anchored joint-credit diagnostic

This is a finite deterministic diagnostic, not a Lean proof or a uniform tail bound. The C++ source, Python runner, JSON result, and run log are frozen alongside this note.

## Scope and anchor status

The four tested midpoints are the first two beyond each named anchor satisfying exactly `M >= 4`, `M` composite, and `2M-3` composite. No additional species restriction was imposed.

- Independently compiled native prefix: even targets through **4,194,304**, hence the tests start above midpoint **2,097,152**.
- Larger retrieved prefix: even targets through **223,093,290**, hence the tests start above midpoint **111,546,645**. This larger provider remains **source inspected, not independently kernel replayed**. The diagnostic does not change that status.

The bank is the prime set `[M+1,2M-3]`. Owners run through the full square cutoff, with target-dividing owners removed. For each owner, the new cap is the minimum of the previous cap and the actual joint ownership/collision mass minus a union of proper reflected strikes. Source three retains its exact actual aligned count. Every physical address is credited once, even when several sources strike it.

## Adaptive cutoffs

The cutoff search includes every prime source in order. These are the least prime cutoffs at which the same refined cap becomes strictly smaller than supply.

| Midpoint M | Target E | Supply | Previous prime | Cap at previous prime | First strict prime z | Cap at z | Strict margin |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 4,194,306 | 140,336 | 659 | 140,572 | **661** | 140,269 | 67 |
| 2,097,154 | 4,194,308 | 140,336 | 641 | 140,359 | **643** | 140,208 | 128 |
| 111,546,646 | 223,093,292 | 5,896,966 | 5,471 | 5,897,758 | **5,477** | 5,896,927 | 39 |
| 111,546,648 | 223,093,296 | 5,896,965 | 5,441 | 5,897,774 | **5,443** | 5,896,090 | 875 |

The original fixed-cut results for `qCut = 7,19,31,97` are retained unchanged in the JSON. At cutoff 97 the caps are respectively **201,620; 169,920; 8,639,715; 11,365,456**, each still above its supply. Enlarging the source bank therefore matters on these four residual inputs.

## Full reflected-horizon check

| M | Floor sqrt(2M-3) | Last prime in horizon | Full-horizon cap = actual loss | Actual strict winners |
|---:|---:|---:|---:|---:|
| 2,097,153 | 2,047 | 2,039 | 112,289 | 28,047 |
| 2,097,154 | 2,048 | 2,039 | 125,735 | 14,601 |
| 111,546,646 | 14,936 | 14,929 | 5,451,021 | 445,945 |
| 111,546,648 | 14,936 | 14,929 | 4,999,837 | 897,128 |

Full-horizon equality is an **exact enumeration check**: all reflected composite owners have been included. It is not a symbolic estimate or a uniform positive-margin theorem. The four observed adaptive cutoffs imply no universal source-size law.

The exact winner/loss/supply ledgers, row upper bounds, proper-square credit guards, credit-union bounds, source monotonicity, and source-three preservation all passed. The adaptive implementation reproduced every earlier fixed-cut count exactly.

## Whole-wave experiment

Every address in the half-open interval `[W*q,W*(q+1))` was checked, starting at `q=1`, with endpoints at least 2 and the search bounded by 1,000,000.

| W | First ordinary gap of endpoint width at least W | Required aligned width there | First completely prime-free whole wave | Containing consecutive-prime gap | Actual / required aligned width |
|---:|---|---:|---|---|---|
| 6 | 23 to 29, width 6 | 7 | `[90,96)`, q=15 | 89 to 97 | 8 / 7 |
| 10 | 113 to 127, width 14 | 17 | `[200,210)`, q=20 | 199 to 211 | 12 / 11 |
| 30 | 1,327 to 1,361, width 34 | 53 | `[10,800,10,830)`, q=360 | 10,799 to 10,831 | 32 / 31 |

The phase-sensitive condition is `Q-P >= 2*W-(P mod W)`. None of the first ordinary threshold gaps contains a complete aligned wave of its named width. This experiment concerns primal whole-wave blockage, not paired MUR blockage.

## Resources and reproducibility

The final run used **one core**, **243,784 KiB peak RSS** (about 238.1 MiB), and **4.20 seconds including compilation**. The sieve took 1.82 seconds. The odd least-factor table and composite bitset used 237,045,332 bytes through 223,101,482; prime-indexed owner histograms remained within the runner's 900 MiB address-space limit.

Run `python Verification/AnchoredJointCreditDiagnostic.py` from the package or project root. The runner builds its temporary C++17 executable with warnings as errors, validates the recorded Lean source hashes, and writes the JSON beside the script. The executable is removed automatically. No Lean source was modified by this work.

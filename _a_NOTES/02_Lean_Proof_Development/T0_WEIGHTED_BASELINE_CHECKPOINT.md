# Twin-Flicker Step 1 / T0 Weighted Baseline Checkpoint

Date: 2026-10-05

## Objective
Lock the original Prefix-Prime Flicker weighted semantics and reproduce the archived control results before introducing +2 paired logic.

## Recovered control
Script: `prefix_prime_flicker_decay_v1.py`

Core semantics:
- Prefix bitmap is the actual prime bitmap in `[0,N!)`.
- Recurring slots are Prefix primes `r > N`.
- `P_j(r)=1` iff `j*N!+r` is prime.
- Slot weight is `1 + sum_j P_j(r)`.
- Per-segment diagnostics include occupancy, decay, births/deaths, XOR flicker, multiplier factorization, return-relief score, bunching z-score, and autocorrelation.

## Exactness gate
Command:

```bash
python3 prefix_prime_flicker_decay_v1.py --self-test
```

Result:

```text
SELF-TEST PASSED: N=5,6,7; segments 1..12 exact against trial-prime oracle
```

## Reproduced broad control
Configuration: `N=7,8,9,10`, segments `1:100`.

| N | N! | recurring slots | occupancy mean | std | CV |
|---:|---:|---:|---:|---:|---:|
| 7 | 5,040 | 671 | 0.360164 | 0.031914 | 0.088611 |
| 8 | 40,320 | 4,227 | 0.306153 | 0.021875 | 0.071450 |
| 9 | 362,880 | 30,965 | 0.265263 | 0.016613 | 0.062629 |
| 10 | 3,628,800 | 258,685 | 0.232336 | 0.012894 | 0.055498 |

The reproduced values match the archived control output exactly at the reported precision.

Local control runtime in this environment: 2.97 s wall; peak RSS 119,604 KB; exit status 0.

## Reproduced N=11 scale control
Configuration: `N=11`, segments `1:50`.

- `11! = 39,916,800`
- recurring slots: 2,428,951
- occupancy mean: 0.232841
- std: 0.010346
- CV: 0.044435

The reproduced values match the archived N=11 control output exactly at the reported precision.

Local control runtime in this environment: 20.41 s wall; peak RSS 314,076 KB; exit status 0.

## Step-1 conclusion
The weighted one-sided control is locked and reproducible. The next code change can therefore be isolated to the paired +2 layer while preserving the original marginal-weight outputs as controls.

## Next implementation surface
The paired extension should branch from `run_N` and add:
- structural +2 channel inventory;
- joint state `T_j(r)=P_j(r)P_j(r+2)`;
- cumulative joint pair weight;
- PP/PC/CP/CC state counts;
- blackout and return intervals;
- channel-support count per multiplier.

The original `wave_prime_mask` and one-sided slot-weight tables should remain unchanged for cross-checking.

# 5UP v2.3 — Shallow Voids and Ordered Shadow Extinction

Research date: 2026-11-21. Standalone finite reference study, not a prime-gap proof or a prospective predictor.

## Core observation

Historical 5UP Voids/Shadows precede the later Pseudoprime timing taxonomy. They are different mathematical axes: a void is a *stage-relative absence of known proper shadows*; Pseudoprime / RSC is a *multiplicative species of a number*. Do not replace either with the other.

For an odd candidate gap interior `I=(p,p+g)` and prime cutoff Q, define

`V_Q(I) = {odd n in I : for every prime q<=Q, not (q<n and q|n)}`.

Primes at their birth coordinate are preserved (`q=n` does not block `n`). The complete finite horizon `Q>=floor(sqrt(max I))` implies `n in V_Q` iff `n` is prime, for `n>1`.

At successive prime stages `q_i`, define disjoint closure deposits

`D_i = V_{q_(i-1)} \ V_{q_i}`.

Then `V_{q0} = D_1 ⊔ ... ⊔ D_h ⊔ V_{qh}` and `|V_{q0}| = sum_i |D_i| + |V_{qh}|`. The *closure sequence* retains `D_i` as **physical ordered coordinates** and the LPF owner `q_i`, not merely their counts. For survivors at a stage, signed `chi4` counts obey the same additive identity. The physical Catalan mass `sum_{n in V_Q} chi4(n)/n²` similarly partitions; v2.3 reports decimal approximations for this rational quantity and exact integer character sums.

## Stage-relative taxonomy

- **Shallow Void (h-stage)**: `n ∈ V_q0` and its *proper first owner* is one of the next `h` primes. Current default `h=2`.
- **Deep Composite Void**: the first owner is after those `h` stages but within the explicitly scanned horizon.
- **Unresolved Persistent Void**: survives the scanned horizon, which is not complete through `sqrt(n)`; never call this prime.
- **True Prime Void**: survives a complete divisor horizon and has no proper prime owner.
- **Prior Shadow**: already blocked by the baseline wheel; not a void at that baseline.

The term *deep composite* is only used when a **specific witnessed proper divisor** closes the coordinate, not merely because it survives many screens. Stage depth differs from prime-power exponent depth and from `Pseudoprime` species.

## Reproduced exact finite fixtures

### Width 34, start 1327, W=210, shallow horizon 2

The 16 odd interior coordinates contain six W210 voids. Source 11 closes `1331=11³` and source 13 closes `1339=13·103`, so two voids are shallow. Sources 17, 19, 23, and 31 close the remaining four. Final source 31 closes `1333=31·43`, and the proper-interior void set is empty. Gap endpoints must still be separately certified prime.

### Same counts, different sequences

Candidate positions `p=1033` and `p=1039`, each with `g=34` and W210, have six initial voids. The first has **zero** 11-owner closures; the second has **one**. Therefore `|V_7|` alone is not enough to determine the next state. These are candidate corridors, not claims of exact consecutive-prime gaps.

### Known gap 1854

At `p=101412319996363309069`, W210 has 421 interior voids. Sources 11 and 13 close 67 unique positions. With source cap 101, 215 survive; with cap 1000, 141 survive. These residuals are **not primes** until a complete proof/certification of the interior. The large-coordinate source audit deliberately leaves that state unresolved.

### Additional finite complete samples, cap 1000

| gap | start | W210 initial | shallow (11/13) | late closures | final | last first owner |
|---:|---:|---:|---:|---:|---:|---:|
| 34 | 1327 | 6 | 2 | 4 | 0 | 31 |
| 72 | 31397 | 15 | 3 | 12 | 0 | 163 |
| 112 | 370261 | 24 | 4 | 20 | 0 | 547 |

The last owner is the maximum LPF among odd interior composites for these completely certified examples. These are not independent inferences of a universal bound.

## Connection to primorial, squarorial and species

- Primorial anchor W fixes the starting void set and q-stage order.
- The program retains both horizon-graded squarorial `W∏_{r²<=N}r²` (N=nextPrime(W)-1) and full squared primorial `W²`, with exact signed midpoint offsets.
- Each closed physical coordinate can be classified retrospectively with its LPF, GPF and 9-class Pseudoprime taxonomy **only when** the divisor horizon is complete. Source/GPF labels are not a replacement for the void lifetime.
- `chi4(n)` is computed for physical struck and surviving coordinates. Source-sign-only approximations are not used.
- A useful predictive next study is `closure-word` comparison at fixed gap width: `q`-indexed strike bitsets, shortest surviving runs, endpoint masks, and depth spectra on candidate coordinates **before using primality labels**.

## Files and execution

The portable package includes the original 5UP `P(n+1)` generator dependency, `5UP_ShallowVoid_ClosureSequence_v2_3.py`, `test_5UP_ShallowVoid_ClosureSequence_v2_3.py`, and this findings file.

```bash
python3 test_5UP_ShallowVoid_ClosureSequence_v2_3.py
python3 5UP_ShallowVoid_ClosureSequence_v2_3.py --owner-cap 1000 --shallow-stages 2 --out-dir 5up_void_sequence_v2_3
```

Outputs: `void_coordinate_histories.csv` (physical point, source, timing status), `void_stage_transitions.csv` (ordered stage state, signed chi4, Catalan moment), `void_sequence_summary.json` (aggregates and extinction stage). No `sorry`, no `decide`, no added axioms; this is Python mathematical research and no new Lean compilation is claimed.

**Proof caution:** A complete stagewise owner sequence is a reorganization of exact divisibility facts. It does not by itself prove a better predictive method; the next experiment needs held-out candidate ranking with equal search budgets and explicit first/last endpoint survival gates.

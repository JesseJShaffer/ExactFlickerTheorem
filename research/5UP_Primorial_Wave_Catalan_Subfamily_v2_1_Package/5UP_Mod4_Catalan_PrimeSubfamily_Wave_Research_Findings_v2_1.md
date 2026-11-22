# 5UP Modulo-4 Catalan / Prime Subfamily / Primorial Wave — Research v2.1

**Date:** 21 November 2026  
**Status:** Executable finite reference completed. No new Lean proof was compiled. No new first-incidence claim or world-record discovery is made.

## Source-aligned definitions

This extends `5UP_Exact_Primorial_Wave_Collision_Spectrum_v2.py`, consulting the actual `ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.lean` source. It preserves that kernel's *five* prime subfamilies:

- `P_Lower = {2,3,5}` with `5` retaining the raw R5 rail while remaining classified `P_Lower`.
- For known primes `p>=7`: `P_R1` (1 mod 12), `P_R5` (5 mod 12), `P_R7` (7 mod 12), `P_R11` (11 mod 12).

The exact mod-4 Dirichlet character is `chi4(n)=0` for even n, `+1` for `n==1 mod 4`, and `-1` for `n==3 mod 4`. Hence prime source R1/R5 has character `+1` and R7/R11 has `-1`. This is part of the **Dirichlet beta(2) / Catalan constant** weighting, `G = sum_{n odd >=1} chi4(n)/n^2`, which includes primes **and composites**. An isolated prime source has the term `chi4(q)/q^2`, but physical composite `n=q*m` has character `chi4(q)*chi4(m)`, not `chi4(q)` alone.

## Exact discovery A: first-gap endpoints are chiral pairs

For odd starting prime `p` and even gap width `g`, define the *two-endpoint prime-only beta(2) contribution* as

`C_end(p,g) = chi4(p)/p^2 + chi4(p+g)/(p+g)^2`.

- **`g==0 mod 4`**: `chi4(p+g)=chi4(p)` and the endpoint contributions reinforce:
  `C_end = chi4(p) * (1/p^2 + 1/(p+g)^2)`.
- **`g==2 mod 4`**: `chi4(p+g)=-chi4(p)` and the endpoint contributions oppose:
  `C_end = chi4(p) * g*(2*p+g)/(p^2*(p+g)^2)`.

The absolute signed-to-unsigned ratio for this second case is exactly

`g*(2*p+g)/(p^2+(p+g)^2)`, asymptotic to `g/p` for `g<<p`.

For the archived gap `1854` starting at `101412319996363309069` (R1) and ending at `101412319996363310923` (R7), the endpoint pair is opposite-sign and the ratio is approximately `1.82818024483266456e-17`. v2.1 stores the full **exact rational** endpoint pair contribution, not just the approximation. The endpoint beta(2) pair is not the complete beta(2) contribution of the interval.

## Exact discovery B: the signed prime-wave clock has twice the return period

For primorial stages `W=30,210,2310,30030`, `W==2 mod 4` and `W==6 mod 12`. Write physical positions `n=kW+u`. For odd u,

`chi4(kW+u) = (-1)^k * chi4(u)`.

For distinct external sources `q1<q2`, the v2 raw union coverage `H(k)` has physical period `W*q1*q2`. Its signed counterpart `Hchi(k)` is anti-periodic:

`Hchi(k+q1*q2) = -Hchi(k)`;  `Hchi(k+2*q1*q2)=Hchi(k)`.

This follows since both q are odd and `q1*q2` is odd. The all-state *integer signed-count mean* is exactly zero over the doubled `2q1q2` cycle. The `1/n^2` physical Catalan amplitudes are **not** periodic; their exact signs are periodic while their magnitudes decay with n.

To compute signed strikes without materializing polynomial expansions, form three signed residue histograms:

`Bchi_m(r) = sum_{u in U, u% m==r} chi4(u)`.

Then

`Hchi(k)=(-1)^k*(Bchi_q1(-kW)+Bchi_q2(-kW)-Bchi_(q1q2)(-kW))`.

The unsigned formula is the same three-histogram inclusion–exclusion with unit weights. v2.1 compares a signed phase only to *endpoint-admissible phases of the same parity*; otherwise the 2-cycle sign flip would make the comparison artificially neutral.

## Exact discovery C: LPF owner differs from the source's Catalan sign

On the `W`-prefix-safe carrier, the first newly active prime `q1` owns a proper composite if its divisor hits after square onset. The following prime `q2` owns a proper composite only when `q1` has not already struck it. `q1/q2` raw overlaps are subtracted once, and `n=q*m` is given its true composite character via the cofactor.

At the known first maximal gap `g=1854` and `W=210`:

| Source | Prime subfamily | Raw hits | Unique LPF-owned proper hits | Physical signed `chi4` sum |
|---|---|---:|---:|---:|
| `q1=11` | R11 (`-1`) | 38 | 38 | **0** |
| `q2=13` | R1 (`+1`) | 32 | 29 | **+1** |
| Overlap correction | — | 3 | 0 additional | included above |
| **Union** | — | **67** | **67** | **+1** |

There are `34` positive and `33` negative physical signed contributions among these 67 struck positions. This confirms the crucial distinction: **source chirality alone does not determine composite chirality**.

## Verification and finite studies

- **7/7 regression test families passed**, covering character multiplicativity, Lean's boundary cases, parity/rail transitions, direct-modulo signed unions, exact rational comparison on a small gap, optional GPF/13-species audits, and the known gap 1854.
- **391 archived wave rows replayed**, all retaining original v2 unsigned strike counts and phase-favorability results. `375` distinct `(p,g,W)` stage records remain after removing 16 repeated high-scale checkpoints. These represent `95` different `(starting prime,gap width)` events; stage rows are *not* independent events.
- With `--factor-audit-max 2000000`, `593` stage-attributed proper strike records received full factorization, GPF subfamily, and indexed Exact Species labels. Of these stage records, `521` were P-B, `63` P/SQ, `7` P/C, and `2` C-A. A physical integer may reappear at more than one stage; these are not 593 globally distinct composites.

### Signed-phase favorability for archived first occurrences

| Primorial stage | Unique stage records | Mean unsigned phase favorability | Mean signed phase percentile (within same parity) |
|---|---:|---:|---:|
| W30 | 95 | 0.5937 | **0.5338** |
| W210 | 94 | 0.6169 | **0.5502** |
| W2310 | 93 | 0.6284 | **0.5027** |
| W30030 | 93 | 0.6481 | **0.4929** |

This does **not** show a consistent high-stage signed predictive advantage; unsigned favorable placement and signed character accounting are different measurements.

### Matched-width controls through 2 million

The original `P(n+1)` prime-wave generator produced `148,933` primes through 2 million. A deterministic sample of up to 25 later same-width gaps was compared with each eligible first occurrence, yielding `124` width/stage comparison rows.

| Primorial W | Matched widths | First-minus-later unsigned favorability | First-minus-later signed favorability |
|---|---:|---:|---:|
| 30 | 38 | +0.0496 | **+0.0898** |
| 210 | 36 | +0.0377 | **+0.0662** |
| 2310 | 30 | +0.0092 | **−0.0285** |
| 30030 | 20 | +0.0097 | **−0.0435** |

These are **descriptive** comparisons. They re-use many gap widths across stages, and the later gaps occur at different numerical scales. They do not support a universal sign-based first-incidence locator. The `+` and `−` direction on signed phase percentiles is also a hypothesis to test, not an established law.

## Recommended v2.2 research test

Compute each feature *before* looking at final prime endpoints for an ex ante, reproducible set of admissible coordinates in prespecified numerical bands. Compare (A) unsigned `D_Q` OMC, (B) unsigned + source-wave collision score, (C) unsigned + `chi4` endpoint pair class, (D) unsigned + full signed composite moment. Report held-out recall of genuine first occurrences at top 1%, 5% and 10% of scored positions, with time/cost per discovery. It must retain both signed and unsigned masks; a signed sum can cancel even when many composites were struck.

For source/formalization follow-up, use existing `FourRailPrimeSpecies.lean`, `PrimeModularSignatures.lean`, `ExactSpecies_canonicalDefinitions.lean`, and the FTDM receiver. A Lean lemma for the anti-periodicity and the exact endpoint-pair cancellation can be proved without conjectural inequalities. A global first-incidence position theorem remains open.

## Boundaries

This script does *not* assert primality of input endpoints; it relies on the published archived first-occurrence coordinates. A nonzero future `D_Q` score never certifies primality. The exact GPF and species fields are populated **only** when the optional bounded factor audit actually completes. Signed `chi4` counts and two-term endpoint fractions are exact; Decimal interior Catalan moments are finite-precision evaluations. No complete new first-incidence certificate follows from the data.

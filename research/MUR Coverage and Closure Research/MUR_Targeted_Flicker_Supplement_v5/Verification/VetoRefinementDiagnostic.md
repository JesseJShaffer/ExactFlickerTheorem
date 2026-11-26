# Grouped veto refinement on four frozen targets

**Finite arithmetic evidence, not a Lean numerical certificate or a uniform margin claim.** The computation reuses the fixed nine-source bank through 31, the same four targets, and all saved owner/supply counts. It performs no large sieve and no reflected-address primality queries.

## Chosen block and arithmetic

The grouped block B contains the primes at most 13. For each source ℓ it is intersected with the existing earlier-veto source set. Primes 2 and 3 already have empty vetoes on the raw mod-12 unit carrier. The nonresonant self-veto is omitted exactly as in the existing definitions.

Write Gℓ=rawℓ minus the union of grouped vetoes. The refined single-source floor is L_B,ℓ=max(0,|Gℓ|−Σ_remaining |Gℓ∩veto_t|). Every count is evaluated by exact CRT interval arithmetic and finite inclusion–exclusion over at most four effective small primes. Pair ceilings are tightened to |Gℓ∩Gt|, using avoidance of the union of the two effective blocks and both proper square clips. The additive floor is Σℓ max(0,L_B,ℓ−Σt<ℓ|Gℓ∩Gt|). The retained credit is the maximum of the frozen previous credit, the largest grouped single floor, and this grouped additive floor. The previous row cap is retained by a minimum.

## Pilot choice at M=111,546,646, p=1009

The exact owned credit union for the fixed Q contains 3,096 addresses on this selected row. The existing lower bound was zero. The following finite pilot justified the modest block through 13.

| Block limit | ell=5 grouped raw | Remaining veto sum | ell=5 floor | Retained union floor | Exact owned Q-union |
|---:|---:|---:|---:|---:|---:|
| 7 | 3,130 | 3,187 | 0 | 85 | 3,096 |
| 11 | 2,845 | 2,639 | 206 | 206 | 3,096 |
| 13 | 2,628 | 2,247 | 381 | 381 | 3,096 |

All pilot grouped raw counts, every remaining-veto count, and every grouped pair count were independently checked by cofactor progression enumeration. Exact here means finite arithmetic enumeration, not a newly certified Lean coverage result.

## Full four-target promotion comparison

Each cap below is the earlier-owner sum plus the unchanged guarded final-source capacity, which is one at all four points. The final source is not silently replaced by its observed zero-loss row.

| M | Supply | Frozen previous cap | Grouped singles only | Grouped floors with original raw pairs | Full grouped floor and pairs | Supply minus new cap |
|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 140,336 | 361,502 | 348,149 | 332,024 | 314,279 | -173,943 |
| 2,097,154 | 140,336 | 246,508 | 239,945 | 232,010 | 224,613 | -84,277 |
| 111,546,646 | 5,896,966 | 13,648,203 | 13,279,198 | 12,850,365 | 12,379,745 | -6,482,779 |
| 111,546,648 | 5,896,965 | 21,352,765 | 20,621,453 | 19,766,847 | 18,826,920 | -12,929,955 |

The new strict arithmetic margin holds at 0 of the four sampled targets. Every new row cap bounds the saved actual losses and is at most its frozen previous cap. This is fixed-Q nonregression; no claim of monotonicity under arbitrary changes to Q is made.

## Selected owners

| M | p | J | Actual rejected J−A | Previous credit | New credit | Previous cap | New cap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 17 | 23,660 | 19,105 | 9,512 | 12,506 | 14,148 | 11,154 |
| 2,097,153 | 19 | 19,924 | 16,128 | 7,409 | 10,362 | 12,515 | 9,562 |
| 2,097,153 | 101 | 2,419 | 1,956 | 323 | 794 | 2,096 | 1,625 |
| 2,097,153 | 1009 | 144 | 115 | 4 | 32 | 140 | 112 |
| 2,097,154 | 17 | pruned: p divides E | — | — | — | — | — |
| 2,097,154 | 19 | 9,962 | 7,927 | 3,705 | 4,911 | 6,257 | 5,051 |
| 2,097,154 | 101 | 1,211 | 983 | 158 | 390 | 1,053 | 821 |
| 2,097,154 | 1009 | 72 | 58 | 0 | 6 | 72 | 66 |
| 111,546,646 | 17 | 629,282 | 534,447 | 253,026 | 332,852 | 376,256 | 296,430 |
| 111,546,646 | 19 | 529,920 | 450,589 | 196,998 | 275,297 | 332,922 | 254,623 |
| 111,546,646 | 101 | 66,677 | 57,299 | 8,488 | 21,013 | 58,189 | 45,664 |
| 111,546,646 | 1009 | 5,160 | 4,466 | 0 | 381 | 5,160 | 4,779 |
| 111,546,648 | 17 | 1,258,562 | 1,068,675 | 506,046 | 665,702 | 752,516 | 592,860 |
| 111,546,648 | 19 | 1,059,842 | 901,666 | 393,991 | 550,596 | 665,851 | 509,246 |
| 111,546,648 | 101 | 133,365 | 114,559 | 16,971 | 42,010 | 116,394 | 91,355 |
| 111,546,648 | 1009 | 10,324 | 8,917 | 0 | 750 | 10,324 | 9,574 |

## Remaining veto loss on independently enumerated rows

| M | p | Exact owned Q-union | Previous floor | Grouped floor | Credit still omitted |
|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 17 | 13,317 | 9,512 | 12,506 | 811 |
| 2,097,153 | 19 | 11,330 | 7,409 | 10,362 | 968 |
| 2,097,153 | 101 | 1,452 | 323 | 794 | 658 |
| 2,097,153 | 1009 | 84 | 4 | 32 | 52 |
| 111,546,646 | 1009 | 3,096 | 0 | 381 | 2,715 |

For the obstructed p=1009 row at M=111,546,646 and ell=5, grouping through 13 leaves 2,628 raw addresses and an actual remaining-veto union of 1,330, hence 1,298 owned credits. The residual single-veto sum is 2,247: the remaining 917 repeated charges exactly explain the gap between the single-source floor 381 and its exact owned count 1,298. Grouping therefore recovers real credit while leaving a measurable residual overlap problem. The exact first-veto partition is a suitable place to account for that residual; no additional block beyond 13, source bank beyond 31, or pair-correction scan was performed here.

## Verification scope and resources

The helper uses general CRT compatibility checks, integer floor division, and small-block inclusion–exclusion. Python independently enumerates the selected raw/grouped cofactor progressions and all remaining vetoes and grouped pairs. Numerical counts are not Lean certificates. The source manifest records the formal definitions and clock/ledger modules used as the mathematical interface; formal verification of those general statements is separate from this finite execution.

The arithmetic helper took 15.975 seconds. The total run including compilation and independent checks took 17.735 seconds, using one CPU in affinity [0] and peak parent/child RSS 39,424/108,072 KiB. The address-space limit was 512 MiB. The only prime-label table ends at 10,559.

The E≤4,194,304 anchor retains its previously compiled status; the E≤223,093,290 anchor remains source-inspected only. These finite comparisons do not change either status.

Reproduce with `python VetoRefinementDiagnostic.py`. The wrapper compiles the adjacent C++17 helper into a temporary directory and deletes the executable afterward. `--pilot` evaluates only the three stated pilot blocks. All frozen inputs and referenced source files remain unchanged.

# Short-window proper credit: four frozen targets

**Finite arithmetic evidence.** This diagnostic reuses the frozen per-owner O/C/J/A counts in `PromotionCapacityDiagnostic.json`. It does not rerun the large sieve, query primality of reflected addresses, certify a new prefix, or prove a uniform tail margin.

## Exact arithmetic evaluated

The source bank is Q={5, 7, 11, 13, 17, 19, 23, 29, 31}. For each nonresonant prime owner p≥5, the raw source row uses k∈[p,min(⌊H/p⌋,⌊(E−ℓ²)/p⌋)], the actual collision mask modulo 12, and p·k≡E (mod ℓ). Exact CRT interval counts give raw cardinalities and each veto count for primes t<p dividing k. The self-veto t=ℓ is omitted exactly when ℓ∤E. The diagonal ℓ=p is empty because these owner rows already satisfy p∤E. The low p=3 row retains its frozen exact aligned cap.

The single-source lower bound is Lℓ=max(0,rawℓ−Σ vetoℓ,t). The first-source additive floor is U_L=Σℓ max(0,Lℓ−Σt<ℓ |rawℓ∩rawt|). The pair count uses lcm(12,ℓ,t) and ℓ's square clip. The retained credit is max(U_L,maxℓ Lℓ,later whole-period maximum, incorporated whole-period maximum). Each final row is capped by both the old collision bound and J minus this retained credit.

Incorporated whole-period coefficients are counted in the exact small original pattern only where a complete period fits. No unproved |R|/(ℓ−1) replacement is used.

## Global promotion comparison

Every displayed cap is the earlier-owner cap plus the guarded final-source capacity. The final capacity is one at each of these frozen points.

| M | Supply | Old collision cap + final | Prior later floor cap + final | Both whole-period caps + final | Short combined cap + final | Supply − short cap |
|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 140,336 | 536,365 | 503,961 | 471,629 | 361,502 | -221,166 |
| 2,097,154 | 140,336 | 469,750 | 313,960 | 300,674 | 246,508 | -106,172 |
| 111,546,646 | 5,896,966 | 27,163,829 | 17,441,814 | 16,489,320 | 13,648,203 | -7,751,237 |
| 111,546,648 | 5,896,965 | 30,723,449 | 28,934,285 | 27,029,297 | 21,352,765 | -15,455,800 |

| M | Single-short floor cap + final | Additive/fallback cap + final | Owners improved beyond whole periods | Full-cap reduction from short counts |
|---:|---:|---:|---:|---:|
| 2,097,153 | 443,909 | 361,502 | 140 | 110,128 |
| 2,097,154 | 286,037 | 246,508 | 160 | 54,167 |
| 111,546,646 | 15,841,883 | 13,648,203 | 102 | 2,841,118 |
| 111,546,648 | 25,740,109 | 21,352,765 | 85 | 5,676,533 |

The final arithmetic margin is strict at 0 of these four targets. These are comparisons of the stated conservative formulas against saved supply counts; a positive observed winner count does not replace a missing cap margin.

## Selected owners

The previous later-source whole-period term vanishes on many short windows. The table separates recovery from incorporated whole periods and recovery from the new small-modulus counts.

| M | p | J | Actual rejected J−A | Later whole max | Incorporated whole max | max Lℓ | U_L | Retained credit | New row cap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 17 | 23,660 | 19,105 | 0 | 5,760 | 5,669 | 9,512 | 9,512 | 14,148 |
| 2,097,153 | 19 | 19,924 | 16,128 | 0 | 0 | 4,639 | 7,409 | 7,409 | 12,515 |
| 2,097,153 | 101 | 2,419 | 1,956 | 0 | 0 | 323 | 323 | 323 | 2,096 |
| 2,097,153 | 1009 | 144 | 115 | 0 | 0 | 4 | 4 | 4 | 140 |
| 2,097,154 | 17 | pruned: p∣E | — | — | — | — | — | — | — |
| 2,097,154 | 19 | 9,962 | 7,927 | 0 | 0 | 2,319 | 3,705 | 3,705 | 6,257 |
| 2,097,154 | 101 | 1,211 | 983 | 0 | 0 | 158 | 158 | 158 | 1,053 |
| 2,097,154 | 1009 | 72 | 58 | 0 | 0 | 0 | 0 | 0 | 72 |
| 111,546,646 | 17 | 629,282 | 534,447 | 28,800 | 156,960 | 150,766 | 253,026 | 253,026 | 376,256 |
| 111,546,646 | 19 | 529,920 | 450,589 | 0 | 115,200 | 123,385 | 196,998 | 196,998 | 332,922 |
| 111,546,646 | 101 | 66,677 | 57,299 | 0 | 0 | 8,488 | 8,488 | 8,488 | 58,189 |
| 111,546,646 | 1009 | 5,160 | 4,466 | 0 | 0 | 0 | 0 | 0 | 5,160 |
| 111,546,648 | 17 | 1,258,562 | 1,068,675 | 57,600 | 313,920 | 301,531 | 506,046 | 506,046 | 752,516 |
| 111,546,648 | 19 | 1,059,842 | 901,666 | 0 | 230,400 | 246,768 | 393,991 | 393,991 | 665,851 |
| 111,546,648 | 101 | 133,365 | 114,559 | 0 | 0 | 16,971 | 16,971 | 16,971 | 116,394 |
| 111,546,648 | 1009 | 10,324 | 8,917 | 0 | 0 | 0 | 0 | 0 | 10,324 |

## Directly measured credit retained by the lower bound

These selected exact Q-union counts use cofactor progression enumeration and ownership vetoes only. Here exact means finite enumeration by this diagnostic; these numerical counts are not Lean certificates or formal coverage results. They make the arithmetic loss visible without testing reflected primality.

| M | p | Exact owned credit union for this Q | Retained lower bound | Credit omitted by this bound |
|---:|---:|---:|---:|---:|
| 2,097,153 | 17 | 13,317 | 9,512 | 3,805 |
| 2,097,153 | 19 | 11,330 | 7,409 | 3,921 |
| 2,097,153 | 101 | 1,452 | 323 | 1,129 |
| 2,097,153 | 1009 | 84 | 4 | 80 |
| 111,546,646 | 1009 | 3,096 | 0 | 3,096 |

## What limits this bound

The raw collision carriers retain their short tails exactly, so a zero full-period quotient does not force the new single-source floor to vanish. The remaining loss is caused by the one-veto-at-a-time subtraction: a cofactor divisible by several earlier primes is charged several times before subtraction is truncated at zero. Similarly, raw pair intersections can overestimate overlap between the owned credit rows. The additive first-source floor is valid but can discard later-source contributions when those ceilings exceed their individual floors.

At M=111,546,646 and p=1009, all nine current single-source floors vanish, although their exact owned credit union contains 3,096 addresses. For ℓ=5 alone, the raw count is 3,651 and the summed veto count is 4,243, while the exact owned credit count is 1,298. This identifies repeated veto charging as a concrete loss of usable credit. Adding further sources does not tighten these existing veto sums; a sharper veto-union ceiling would target the measured loss directly. The optional bank through 59 was not run.

## Formal interface still to complete

The compiled ShortWindowCredit module identifies raw and individual-veto sets with their small-modulus windows. The compiled ShortCreditUnion module proves the first-source partition and the conservative union floor using cardinalities of actual raw-set intersections. This diagnostic evaluates those pair cardinalities by the exact CRT interval formula at lcm(12,ℓ,t), and checks selected cases by direct enumeration. A dedicated Lean equality connecting each physical raw-pair intersection to that clipped CRT window has not yet been supplied. The finite computations do not fill that formal interface gap. Even after that bridge is proved, the four observed strict-margin deficits remain quantitative obligations.

## Independent finite checks and resources

Direct progression enumeration checks every selected source's raw row, every individual earlier-prime veto, and all selected source-pair intersections for p=17,19,101,1009 at M=2,097,153, plus p=1009 at M=111,546,646. This also counts the exact owned credit union on those modest rows, without testing reflected primality. The JSON preserves every owner result and each selected validation.

Direct validation visits 71,376 raw addresses in total. The run uses one CPU, peaks at 27,304 KiB RSS, and takes 17.578 seconds. The only prime table constructed ends at 10,559; it supplies source labels and veto primes.

The smaller anchor E≤4,194,304 retains its independently compiled status. The larger anchor E≤223,093,290 remains source-inspected only. No anchor status is changed by this diagnostic.

Reproduce with `python ShortWindowCreditDiagnostic.py` in this directory. The default bank ends at 31. All frozen inputs and referenced source hashes are checked for changes during the run.

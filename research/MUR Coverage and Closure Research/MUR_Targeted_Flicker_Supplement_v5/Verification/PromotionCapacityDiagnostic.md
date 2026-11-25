# Promotion capacity: four beyond-anchor diagnostics

**Status: finite numerical evidence, not a Lean certificate or a universal tail bound.** The two residual midpoints immediately beyond each recorded anchor are reused. The stronger anchor retains its source-only verification status. No old diagnostic artifact was modified.

## Physical candidate bank and final source

Let H=M−1, C(M)={prime g : M+1≤g≤2M−3}, and S=|C(M)|. Choose q as the largest prime at or below √H and r as the next prime. The candidate bank keeps g exactly when its reflection n=2M−g is prime or minFac(n)≥q. Prime seeds below q remain candidates. Its actual failed donors are counted independently of the owner-row sums.

| M | q / r | S | Earlier-clear candidates | Actual final-source failures | π(⌊H/q⌋)−π(q−1) | Guarded cap | H<q·r |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| 2,097,153 | 1,447 / 1,451 | 140,336 | 28,047 | 0 | 1 | 1 | yes |
| 2,097,154 | 1,447 / 1,451 | 140,336 | 14,601 | 0 | 1 | 1 | yes |
| 111,546,646 | 10,559 / 10,567 | 5,896,966 | 445,945 | 0 | 1 | 1 | yes |
| 111,546,648 | 10,559 / 10,567 | 5,896,965 | 897,128 | 0 | 1 | 1 | yes |

The guarded cap is zero when q divides 2M and otherwise equals the displayed prime-prefix difference. None of these four final sources divides its target. All four intervals lie below q·r, so the sole catalog entry is q². Whether that entry is an actual failure is determined by primality of its reflected donor.

| M | H | q² | q·r | ⌊H/q⌋ | Sole reflected donor 2M−q² | Prime? |
|---:|---:|---:|---:|---:|---:|:---:|
| 2,097,153 | 2,097,152 | 2,093,809 | 2,099,597 | 1,449 | 2,100,497 | no |
| 2,097,154 | 2,097,153 | 2,093,809 | 2,099,597 | 1,449 | 2,100,499 | no |
| 111,546,646 | 111,546,645 | 111,492,481 | 111,576,953 | 10,564 | 111,600,811 | no |
| 111,546,648 | 111,546,647 | 111,492,481 | 111,576,953 | 10,564 | 111,600,815 | no |

## Earlier credits plus guarded final capacity

For each nonresonant earlier owner p<q, the computation retains min(old row cap, |Jₚ|−|Xₚ,Q|), where Jₚ is the actual LPF-owned/collision intersection and Xₚ,Q is the union of proper reflected strikes from prime sources at most z. A physical address struck by several sources is subtracted once. The p=3 row retains its exact aligned count. The final q row is excluded from the earlier sum and charged by the guarded catalog capacity.

| M | Credit cutoff z | Role | Earlier cap | Final cap | Combined cap | S−combined cap | Candidate floor |
|---:|---:|:---|---:|---:|---:|---:|---:|
| 2,097,153 | 659 | predecessor | 140,572 | 1 | 140,573 | -237 | 0 |
| 2,097,153 | 661 | prior first success | 140,269 | 1 | 140,270 | +66 | 67 |
| 2,097,154 | 641 | predecessor | 140,359 | 1 | 140,360 | -24 | 0 |
| 2,097,154 | 643 | prior first success | 140,208 | 1 | 140,209 | +127 | 128 |
| 111,546,646 | 5,471 | predecessor | 5,897,758 | 1 | 5,897,759 | -793 | 0 |
| 111,546,646 | 5,477 | prior first success | 5,896,927 | 1 | 5,896,928 | +38 | 39 |
| 111,546,648 | 5,441 | predecessor | 5,897,774 | 1 | 5,897,775 | -810 | 0 |
| 111,546,648 | 5,443 | prior first success | 5,896,090 | 1 | 5,896,091 | +874 | 875 |

At all four previously successful cutoffs, the new quantitative promotion inequality remains strict; the margins are 66, 127, 38, 874. At all four predecessor cutoffs it remains non-strict. The two saved cutoffs bracket the transition for the new cap at every sampled target; no new adaptive cutoff sweep was performed.

The actual candidate bank is much larger than its formula-derived numerical floor at these cutoffs. The one-address final-source capacity is small; the difficulty lies in bounding the earlier losses tightly enough. Replacing a zero refined final row by the unconditional one-address catalog can lose one unit of sharpness. The JSON preserves both values rather than silently substituting the sharper observed row.

## Where whole-period credit floors vanish

For an outer owner p≥5 and a later prime credit source ℓ>p, the verified clock construction uses D=lcm(∏ₛ<ₚ s,12), period Dℓ, and the exact square-clipped cofactor length N=max(0,min(⌊H/p⌋,⌊(2M−ℓ²)/p⌋)+1−p). Its complete-period lower term is ⌊N/(Dℓ)⌋·|Rₚ|. The following geometry is computed with arbitrary-precision integers, without enumerating the enormous residue alphabets.

| M | First geometric zero owner | First included nonresonant zero owner | Smallest later ℓ | D | Dℓ | Clipped length N |
|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 17 | 17 | 19 | 60,060 | 1,141,140 | 123,345 |
| 2,097,154 | 17 | 19 | 23 | 1,021,020 | 23,483,460 | 110,358 |
| 111,546,646 | 19 | 19 | 23 | 1,021,020 | 23,483,460 | 5,870,858 |
| 111,546,648 | 19 | 19 | 23 | 1,021,020 | 23,483,460 | 5,870,858 |

For a fixed p, increasing ℓ enlarges the period and cannot enlarge the square-clipped interval. Consequently, if the smallest available later source already yields zero complete periods, every later source in either saved cutoff has zero such term. The JSON separately records owners for which no later source is available at the chosen cutoff. A zero whole-period floor does not mean zero actual credit: the exact partial-period term remains. This quantifies why the complete-period floor alone cannot recover the observed union credits throughout these samples.

## Verification scope and reproducibility

The C++ program uses an odd least-prime-factor sieve through the largest target. It checks the candidate/earlier-loss identity, winner/final-failure partition, exact catalog failures, all individual row minima, proper strike guards, monotonicity at the two cutoffs, and source-three preservation. The Python wrapper confirms that supply, winners, losses, and both reproduced full caps match the frozen anchored diagnostic exactly. It also checks source hashes before and after execution. No output here constitutes a new formally verified finite anchor or an all-target estimate.

Run `python PromotionCapacityDiagnostic.py` from this directory. The wrapper compiles a temporary C++17 executable, confines it to 900 MiB of address space and one available CPU, then removes the executable. The JSON includes every nonresonant owner row at both cutoffs, exact input/source hashes, anchor verification statuses, and resource measurements.

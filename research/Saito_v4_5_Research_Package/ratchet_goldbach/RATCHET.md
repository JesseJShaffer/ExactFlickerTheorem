# Fixed upper arm, moving lower arm, and the Repeating Middle

## Physical addresses and the two uses of H

For each HQ anchor H take M_i=H+i and E_i=2M_i. The rolling global upper primes obey M_i<g≤E_i−3 and the strict lower endpoint is x_i=E_i−g. W counts every prime x_i, including 3; the diagonal g=M_i is excluded. All stepped carriers below keep the physical upper g fixed. The lower x_i advances by two per step. The native inverse orientation that fixes a lower prime would define a different address intersection.

HQ's initial upper bank R consists of primes g∈[H,2H), intersected at each target with the strict global bank. This distinction permits a new proper lower endpoint where the initial lower endpoint was 1. The anchored lower core is C(H)=[⌊H/4⌋,⌊3H/4⌋]. We also measure the moving core x_i∈C(M_i) on the same R.

The original FactorialCosetOMCRatchet source uses its local variable H as a reset span. With a distinct name S its formulas are R(S,j)=S−1−2j and F(s,j)=3+2(s+j), with sum S+2+2s. For the pinned *original* proper upper g≤2H−3, the exact embedding in the HQ ladder uses **S=2H−2, s=i, j=(2H−3−g)/2**. On reset one can use S'=E_i−2, s'=0, j'=j+i. Then R(S',j')=R(S,j) and the lower coordinate still equals x_i. Separately the native geometric width theorem for C(S) assumes 4|S and 4|Δ; its width identity should not be applied directly with Δ=1 or 2. We evaluate the floors at the actual endpoints. The receipt includes both endpoints in C(S) and both in C(S') on the original proper upper slots, in addition to HQ's C(H), C(M_i) and the separate both-endpoint C(E_i) diagnostic. Inspection of the source also shows that the universal stepping-survival declaration takes actual prime witnesses as a hypothesis. [Native factorial-coset one-arm theorem](https://drive.google.com/file/d/1sZidTo6NxNSpajLqZzaCMyVBvDpf3XD_/view)

For a k-target prefix, the fixed upper addresses whose lower reflections remain in **every** moving C(M_i) are the primes in the intersection of R, all proper upper banks and

    [ 2(H+k−1)−⌊3(H+k−1)/4⌋,  2H−⌊H/4⌋ ].

Both moving endpoints in upper coordinates increase monotonically. This fixes a set of stationary prime carriers. Within it there may be different successful witnesses at each target. The subset of upper primes witnessing every one of three consecutive core targets is empty in these tests, by the modulo-three obstruction below.

## Exact transition, factor ownership, and forced replacement

For each step the receipt contains the counts on the common upper primes: prime→prime persistence, composite→prime release, prime→composite block, composite→composite turnover of the LPF. Separate entrant and exit winner counts cover the moving boundaries. On *each* carrier the exact identity is

    W_next − W_old = release − block + entrant_winners − exit_winners.

Every odd x satisfies gcd(x,x+2)=1. Thus the two composites on a common stationary upper prime have different LPFs. They may still both be composite. Across a jump of d targets the exact gcd is gcd(x,d); a fixed odd owner can recur when d is one of its multiples.

At E≡2 mod 6, an upper prime g>3 has residue 1 or 2 mod 3. One of x=E−g and x+2 is divisible by 3. On the proper global common bank, both can be prime only for the pair (x,x+2)=(3,5). Its physical upper is g=E−3. Hence the global persistence count on this phase is exactly [E−3 prime], and every common composite→prime release comes from old LPF 3. Inside the rolling core x>3 even this exception disappears. On any three consecutive frames one of x,x+2,x+4 is a multiple of 3. A core donor cannot serve all three. These conclusions apply to a *fixed* g. They leave room for other g on the next target.

At the Run 36 peak, E=75,562,772, every one of the 18,890,694 natural addresses of the old lower middle core remains in the new geometric core. Its 1,058,187 common stationary prime upper addresses split into 0 persistent prime pairs, 107,173 releases (all old LPF 3), 88,569 new blocks, and 862,445 composite→composite transitions with distinct LPFs. Full geometric overlap and wholesale replacement of witnesses occur on the same step.

## A lower transfer from a frozen anchor

Fix the common upper bank above once for the entire k-target prefix. From it retain the anchor addresses whose initial lower is prime or initially composite with LPF≤13. Call this fixed set A. For a later target let B=H+k−2, y=⌊3⌊√B⌋/4⌋. Strike the addresses of A whose *current* lower x has a proper prime factor ≤y. Denote the survivors by D. Every remaining composite in the actual interval [l,u] of reflected common addresses has a unique semiprime form pt, with y<p≤t prime: (y+1)³>B. The reciprocal clip is

    y<p≤⌊√u⌋,    max(p,⌈l/p⌉)≤t≤⌊u/p⌋,    E_i−pt nonzero mod 3.

The last test is necessary since the stationary upper is a prime greater than three. Sum the prime counts on these disjoint ordered strips, including p=t, to obtain Qcap. This cap may include addresses outside A. It follows that **max(0, |D|−Qcap)** is a rigorous lower bound for winning addresses of A on this target. It uses the anchor primes and owner classes, known small-prime strike positions at the target, and prime counts in the bounded *cofactor* intervals. It does not use primality of the remaining target endpoints. The minimum of these lower bounds is a simultaneous finite certificate across the ladder.

For comparison put z=⌊(M_i−1)^(1/4)⌋. After excluding proper strikes ≤z, let h be the number of distinct proper primes bigger than z striking the same lower address, with p²≤x. The geometrically unrestricted cold lower bound is F=M₀−M₁. After the head, h ranges from 0 to 3. The contribution 1−h is too small by 1 at h=2 and by 2 at h=3. For stationary upper addresses selected by the anchor A one may therefore add counts of 2-owner addresses plus twice the counts of 3-owner addresses to F. This needs actual multiple-owner information on **that selected set only**. Another bound replaces the first-order contribution of A by its |D|−Qcap certificate, leaving the original first-order estimate elsewhere. The hybrid column takes the maximum of these two bounds, F, the nonnegative reservoir floor, and zero. On this sample the partial owner correction produces the strongest minimum, sometimes tying a different bound.

The full cold fourth-root identity already counts W exactly after including all the pair and repeated-triprime corrections. No sound lower bound can exceed that result. The gain from the hybrid is against the cold *first-order truncation*. The anchor labels alone do not supply the extra owner incidences.

## Exact finite receipts

| Anchor H | k | Minimum global W | Minimum W in fixed R | Minimum W in moving lower core | Minimum W in common stationary core | Cold first-order minimum | Anchored hybrid minimum | Anchor semiprime-floor minimum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 342 | 30 | 11 | 11 | 3 | 2 | 10 | 10 | 2 |
| 342 | 120 | 11 | 5 | 2 | 0 | 10 | 10 | 0 |
| 2,097,153 | 30 | 13,661 | 13,660 | 6,603 | 6,603 | 11,457 | 12,245 | 3,622 |
| 2,097,153 | 120 | 13,632 | 13,627 | 6,603 | 6,603 | 11,457 | 12,101 | 3,017 |
| 37,781,386 | 30 | 170,041 | 170,041 | 83,169 | 83,168 | 139,096 | 148,313 | 49,668 |
| 37,781,386 | 120 | 170,041 | 170,041 | 83,169 | 83,168 | 139,096 | 148,313 | 37,913 |

For the auxiliary four-target prefix at H=3,319, the true minimum is 68, the cold first-order minimum is 67 and the hybrid is 68. At H=342 the common 120-target core first has zero winners at M=346, and the static lower C(342) on the fixed R first has zero winners at M=439. On the large-scale targets the finite geometric and arithmetic effects differ even when every instantaneous core has many winners. The file tracks the running intersection of stationary winning addresses explicitly.

For the 120-target ladders the global minimum, moving-core minimum, and hybrid minimum are:

| H | E mod 6 | Global W | Moving core W | Hybrid lower bound |
|---:|---:|---:|---:|---:|
| 342 | 0 | 24 | 7 | 21 |
| 342 | 2 | 11 | 2 | 10 |
| 342 | 4 | 14 | 4 | 13 |
| 2,097,153 | 0 | 27,326 | 13,225 | 24,580 |
| 2,097,153 | 2 | 13,632 | 6,603 | 12,101 |
| 2,097,153 | 4 | 13,677 | 6,623 | 12,302 |
| 37,781,386 | 0 | 340,771 | 166,915 | 305,332 |
| 37,781,386 | 2 | 170,041 | 83,169 | 148,313 |
| 37,781,386 | 4 | 170,365 | 83,397 | 156,204 |

Every frame also records exact (upper residue mod 12, lower residue mod 12) witness counts. These labels retain both chiral signs where nonzero, including the low-prime exception in the full ledger. Rebuild with python3 -B run.py. Python integers encode sets of odd physical addresses, and intersections are checked by bit cardinality. The endpoint-derived sieve is cross-checked by trial division on the two small ladders. All signs and margins are integer comparisons. The finite one-arm gains do not establish a uniform positive lower bound on every even frame.

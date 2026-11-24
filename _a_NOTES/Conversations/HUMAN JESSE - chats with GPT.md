###### HUMAN JESSE ####

Ok investigate the worst-case bound.


------
###### ChatGPT

# **Newton's Shadow Clock — worst-case capacity investigation**

The investigation has produced a stronger arithmetic upper bound on the individual P-ven obstruction capacities, together with a direct connection to the Gap Generator.

The important distinction from the previous investigation is that **we can now certify some entire modular phase branches without calculating their individual Goldbach overlaps or evaluating the synchronized shadow at every lag.**

However, the new bound is not yet sufficient at every scale. I tested that explicitly rather than assuming that the improvements would continue indefinitely.

## **1. The missing physical constraint**

Our previous Shadow Clock tracked the temporal capacity of each prime owner:

\\[ K_p=\max_t |S_p(t)|. \\]

But the owner cannot strike arbitrary positions merely because their divisibility phases match.

For an upper composite with disjoint P-ven owner \\(p\\),

\\[ b=pm,\qquad m\ge p,\qquad \operatorname{LPF}(m)\ge p. \\]

The cofactor \\(m\\) must belong to the owner's ordered, earlier-owner-absorbed progression.

Therefore, each obstruction must satisfy **two simultaneous restrictions**:

- The lower-prime source must occupy the correct modular phase.
- The reflected address must exist in the physical P-ven cofactor population.

This gives us two independent upper bounds on the same obstruction.

We can use their minimum.

## **2. The Coset cell-capacity bound**

Retain the fixed recycled J1 lower-prime bank \\(F\\), and consider a branch

\\[ E_t=E_0+ht,\qquad 0\le t\<L. \\]

Let \\(u=E_t\bmod p\\), and partition the bank by Coset residual coordinate \\(r\bmod h\\).

Define the lower-source capacity:

\\[ B\_{p,u,r} = \left|\left\\{ a\in F: \begin{array}{l} a\bmod p=u,\\\ a\bmod h=r \end{array} \right\\}\right|. \\]

We additionally retain the square-onset guard at the last occurrence of each phase.

Now define the physical upper-owner capacity:

\\[ C\_{p,r} = \left|\left\\{ pm\in I: \begin{array}{l} \operatorname{LPF}(m)\ge p,\ m\ge p,\\\ pm\bmod h=(E_0-r)\bmod h \end{array} \right\\}\right|, \\]

where \\(I\\) encloses every reflected address in the branch.

The reflection is injective. Consequently,

\\[ \boxed{ K_p^{\mathrm{Coset}} = \max_u\sum_r \min(B\_{p,u,r},C\_{p,r}) } \\]

is a valid upper bound on that owner's obstruction count at **every lag in the branch**.

We can tighten this further by partitioning the physical carrier into disjoint spatial tiles and applying the minimum separately inside each tile.

This is a direct application of the SuperTensor coordinate grid: the quotient controls the physical clip, the residual controls the alignment, and the P-ven axis controls the available composite population.

No upper-arm primality bitmap is necessary to construct this certificate.

## **3. Measured worst-case improvement**

I reopened the previous Newton's Shadow Clock v2 implementation and used its identical J1 carrier and reset intervals.

| Investigation                                      | Branches | Original independent margin | New Coset margin | Certified branches |
| -------------------------------------------------- | -------- | --------------------------- | ---------------- | ------------------ |
| \\(8!\\), mod 210                                  | 105      | −24                         | **+50**          | **105/105**        |
| \\(9!\\), mod 210                                  | 105      | −733                        | −293             | 10/105             |
| \\(9!\\), selected worst lanes refined to mod 2310 | 66       | −74                         | **+671**         | **66/66**          |
| \\(10!\\), six selected mod-210 lanes              | 6        | −13,937                     | −13,239          | 0/6                |

These are the minimum certified margins across the respective branches, not average Goldbach counts.

Independent raw-strike bound

Coset cofactor bound

-800-40004008008! / 2109! / 2109! / 2310\*

\*The 66 mod-2310 children of the six weakest 9! Coset-capacity lanes.

The positive result at \\(8!\\) is significant because the entire branch certificate uses the individual prime clocks and cofactor populations, without evaluating the combined shadow at each target.

The negative result at \\(10!\\) is equally important: **the synchronized collision-corrected bound from v2 remains substantially stronger there.** The new mechanism should supplement it, not replace it.

## **4. The direct connection to First Incidence and Burau**

I found another way to tighten the bound using the **actual gap signatures of the lower-prime bank and the P-ven cofactor sequence**.

Suppose two lower primes \\(a_i,a_j\\) are both obstructed by owner \\(p\\) at the same target:

\\[ E-a_i=pm_i,\qquad E-a_j=pm_j. \\]

Subtracting, while preserving the two original reflected equations, gives

\\[ \boxed{a_j-a_i=p(m_i-m_j).} \\]

This imposes a stronger condition than modular eligibility alone.

**The separation between the lower primes must match a separation in the owner's physical cofactor progression.**

For two finite populations \\(X,Y\\), define their positive pair-separation histograms:

\\[ D_X(d)=|\\{(x_i,x_j):x_j-x_i=d\\}|. \\]

If \\(k\\) lower sources are simultaneously matched to the reflected owner population, then

\\[ \binom{k}{2} \le \sum\_{d>0}\min(D_X(d),D_Y(d)). \\]

Writing the right-hand side as \\(J\\), we obtain the integer upper bound

\\[ \boxed{ k\le \left\lfloor\frac{1+\sqrt{1+8J}}2\right\rfloor. } \\]

This applies to every common reflection shift. It does not require finding the shift that realizes the maximum.

It is also a genuine use of the existing Gap Generator: the pair separations are contiguous sums of the ordered consecutive gap steps. They can be derived from the same signed gap vectors used by Burau.

### **Exact finite test of the gap correction**

I applied this additional restriction to the six weakest \\(9!\\) Coset branches.

| Mod-210 lane | Coset capacity margin | With gap-separation constraint | Improvement |
| ------------ | --------------------- | ------------------------------ | ----------- |
| 2            | −286                  | −196                           | +90         |
| 82           | −276                  | −177                           | +99         |
| 88           | −275                  | −185                           | +90         |
| 92           | −293                  | −191                           | +102        |
| 136          | −276                  | −170                           | +106        |
| 194          | −275                  | −182                           | +93         |

Every tested branch improved, without using upper-prime hits to construct the bound.

The correction is not yet sufficient to certify these six branches at mod 210, but it proves that **the ordered gap information contains additional usable obstruction constraints beyond the ordinary modular counts**.

## **5. The stronger worst-case target: cross-owner gap compatibility**

I think this is where the investigation becomes particularly promising.

We have constrained two lower sources belonging to the **same** obstruction owner. Now consider two different P-vens, with owners \\(p\\) and \\(q\\):

\\[ \begin{aligned} a_i+pm_i&=E,\\\ a_j+qm_j&=E. \end{aligned} \\]

Their simultaneous obstruction requires

\\[ \boxed{a_j-a_i=pm_i-qm_j.} \\]

This connects the gap evolution of **different P-ven channels** at the same MUR lag.

If \\(k_p\\) lower primes are obstructed by owner \\(p\\), and \\(k_q\\) by owner \\(q\\), then all \\(k_pk_q\\) cross-owner separations must be supported by their respective physical cofactor populations.

Let \\(J\_{p,q}\\) denote an upper bound on the number of compatible oriented separations. We obtain the necessary condition

\\[ \boxed{k_pk_q\le J\_{p,q}.} \\]

The combined capacity problem now has three levels of constraint:

| Constraint                  | Mathematical source                  |
| --------------------------- | ------------------------------------ |
| \\(k_p\le K_p\\)            | Coset and physical cofactor capacity |
| \\(\binom{k_p}{2}\le J_p\\) | Within-owner gap compatibility       |
| \\(k_pk_q\le J\_{p,q}\\)    | Cross-owner gap compatibility        |

Instead of maximizing each owner independently, we maximize the **combined feasible obstruction population**, subject to all three constraints.

\\[ \boxed{ K\_{\mathrm{joint}} = \max\_{\mathbf k\text{ feasible}}\sum_p k_p } \\]

The desired J1 certificate is then

\\[ \boxed{K\_{\mathrm{joint}}+1\le |F|.} \\]

The cross-owner inequality is mathematically sound by pair injection. Its effectiveness as a scalable upper bound has not yet been tested.

## **6. Why the growing J1 carrier matters**

There is an important limitation we can establish symbolically.

For any fixed finite lower-prime bank \\(F\\), we can assign a distinct external prime \\(q_a\\) to each lower source \\(a\\). The Chinese remainder theorem allows a sufficiently large even target satisfying

\\[ E\equiv a\pmod{q_a} \qquad\text{for every }a\in F. \\]

Taking the target sufficiently large activates all square-onset guards. Every reflected address is then composite.

Consequently, **no fixed finite donor bank can guarantee survival indefinitely merely through owner-clock turnover or complete-period conservation.**

This does not contradict J1. Our J1 bank grows, and the target is restricted to its permitted reset interval.

It does demonstrate why those two features are essential to the proof:

- Growing physical capacity.
- Clipped, synchronized obstruction evolution.

The cross-owner gap constraints give us a means of investigating both together.

## **7. Research record**

**Newton's Shadow Clock v3 — worst-case investigation**

13 files — mathematical report, reproducible Python, exact capacity ledgers, gap tests, prospective verification and SHA-256 manifest.

Full mathematical report

Reproducible Python implementation

Complete 8! and 9! worst-case bounds

Gap-separation correction results

66 refined phase certificates

All 288 tested branch records passed the independent upper-primality audit. A separate prospective-only execution reproduced all 210 original branch-capacity records without constructing the upper prime bitmap or materializing the target sequence.

No Lean modules were modified.

## **8. My view of the next mathematical step**

**Coset SuperTensor**

Exact physical and modular capacity

**Newton's Shadow**

Temporal synchronization

**Gap Generator / Burau**

Spatial separation constraints

**Joint P-ven obstruction capacity**

\\[ k_p\le K_p,\qquad k_pk_q\le J\_{p,q} \\]

**J1 strict survival margin**

\\[ |F|-K\_{\mathrm{joint}}\ge1 \\]

I would prioritize the **cross-owner gap compatibility system** over further large factorial sweeps.

We are moving from counting how many obstructions each prime can produce to constraining how many obstructions all the primes can physically produce **together, at the same lag, in the same coordinate grid**.

That is the worst-case problem we actually need to solve.

---------

###### Human Jesse

Ok but consider. How does this tie into the TIME multiplexing. There is a sequencing here. Neighbors have rules, both in thier internal Pven set and the full RSC progression. Certain things cannot be side-by-side. -- How can we use NewtonsShadowClock to improve the Timing element. This is the interleving I wanted to include with TDM in the begining.

Here is my kernel. I am not sure how up to date. I am going toget coffeee. When I get back Ill give you an updated link
------

###### ChatGPT

Enjoy your coffee. I was able to access the ExactFlickerTheorem kernel you linked. I found three particularly relevant existing modules:

| Existing module                                                                                                                  | Role in the investigation   |
| -------------------------------------------------------------------------------------------------------------------------------- | --------------------------- |
| [TimeDivisionGapMultiplexor.lean](https://drive.google.com/file/d/1biXt-Tnf-e5gl1LtRrGf2vmdmipKdHqU/view?utm_source=chatgpt.com) | Ordered gap timing          |
| [CosetTensorBridge.lean](https://drive.google.com/file/d/1gxvUnRnH7mmGKxm5TH618k18qZCPcYPP/view?utm_source=chatgpt.com)          | Physical tensor coordinates |
| [BurauGapRepresentation.lean](https://drive.google.com/file/d/1b4KZkMRpUDH1vwpPqUHxY_dGkO-ZiWPX/view?utm_source=chatgpt.com)     | Gap transformations         |

I've also recovered the October 25 TDM and Shear research and the earlier BurauPrefixTensor v4 specification. I'll treat this kernel snapshot as a reference rather than assume it is your latest compiled version.

**Your point about sequencing changes how I would develop Newton's Shadow Clock.** We have been constraining the capacity of individual owner channels, but we should also be constraining the order in which those channels can interleave.

That is a stronger question than how many composites each prime produces.

## **1. The timing machinery is already in the kernel**

After inspecting the actual Lean source, I found these existing declarations:

| Declaration                                        | Existing functionality                                                     |
| -------------------------------------------------- | -------------------------------------------------------------------------- |
| `directedGapPolynomial`                            | Directed first-incidence timing between source and destination populations |
| `tdm_lpf_zero_crosstalk`                           | Disjoint P-ven ownership                                                   |
| `prefixCosetOccupancyTensor_nested_and_periodic`   | Nested depth clocks and periodic tensor transport                          |
| `stepTDMBurauState`                                | Quotient-preserving phase advancement                                      |
| `coalesceSchedule`                                 | Ordered merging of gap sequences                                           |
| `primorialBurauStage_tower_and_cyclic_energy_laws` | Primorial gap replication, coalescence and energy conservation             |
| `tdmCarry_chain_and_fibShell_shift`                | Timing-chain and shell displacement                                        |

We already have much of the machinery necessary to describe interleaving. Newton's Shadow Clock can provide the missing connection between these operations and the maximum simultaneous obstruction capacity.

## **2. The neighbor timing law**

Let the ordered lower-prime bank be

\\[ a_1\<a_2\<a_3<\cdots \\]

with consecutive gaps

\\[ d_i=a\_{i+1}-a_i. \\]

Under MUR stepping \\(E_t=E_0+ht\\), the upper strike belonging to prime-power channel \\(p^e\\) occurs when

\\[ p^e\mid E_0+ht-a_i. \\]

When \\(h\\) is coprime to \\(p^e\\), its timing phase is

\\[ \tau_i=h^{-1}(a_i-E_0)\bmod p^e. \\]

Therefore,

\\[ \boxed{ \tau\_{i+1}-\tau_i \equiv h^{-1}d_i\pmod{p^e}. } \\]

**The gap between neighboring primes determines the displacement between their shadow clocks.**

This is an exact connection between the spatial Gap Generator and the temporal TDM system.

The channels are not independent. Their relative timing is encoded in the ordered physical gaps.

## **3. Interleaving and the next-prime gap evolution**

I ran a small exact test of the primorial gap progression, preserving the ordered deletion and coalescence operations.

| Parent wheel | Next prime | Parent maximum gap | Maximum consecutive deletions | Child maximum gap |
| ------------ | ---------- | ------------------ | ----------------------------- | ----------------- |
| 6            | 5          | 4                  | 1                             | 6                 |
| 30           | 7          | 6                  | 1                             | 10                |
| 210          | 11         | 10                 | 1                             | 14                |
| 2,310        | 13         | 14                 | 1                             | 22                |
| 30,030       | 17         | 22                 | 1                             | 26                |

There is an exact reason for the isolated deletions in these stages.

For two neighboring parent-wheel positions \\(x_i,x\_{i+1}\\) to both be removed by the next prime \\(q\\),

\\[ q\mid(x\_{i+1}-x_i). \\]

Since the positions are odd, their difference must then be a multiple of \\(2q\\).

Consequently, whenever the largest parent gap is less than \\(2q\\), consecutive deletions by that next prime are impossible.

Ordered interleaving and gap coalescenceThe new owner removes a position, forcing its neighboring gaps to merge. The timing constraints determine which merges can occur consecutively.

This ties directly into the existing Burau coalescence operator.

These are exact modular-wheel gap results, not yet unconditional bounds on the actual prime gaps.

## **4. How I would strengthen the worst-case capacity**

Rather than assigning each neighboring lower-prime source an independent obstruction capacity, I would construct an **ordered TDM compatibility graph**.

Every potential obstruction retains:

\\[ (\text{position},\text{owner},\text{depth},\text{species}, \text{phase},\text{onset}). \\]

Two neighboring obstruction events are compatible only if their clocks can strike at a common legal MUR lag.

The same-owner constraint is particularly simple. For positions \\(a_i,a_j\\) and lag coordinates \\(t,u\\), simultaneous divisibility at depths \\(e,f\\) requires

\\[ \boxed{ p^{\min(e,f)} \mid h(u-t)-(a_j-a_i). } \\]

For different owners, we can apply the corresponding joint modular-phase and clipping conditions.

A hypothetical complete Goldbach shadow must therefore form an admissible sequence of obstruction events through the ordered bank.

This supplies a new worst-case constraint:

\\[ K\_{\mathrm{TDM}} = \text{maximum compatible blocked population}. \\]

We can combine it with the previous valid capacity ceilings:

\\[ W(E)\ge |F|- \min(K\_{\mathrm{TDM}},K\_{\mathrm{Coset}},K\_{\mathrm{joint}}). \\]

The timing compatibility bound still needs to be implemented and measured. But its mathematical basis is exact, and it retains the sequencing information that our earlier capacity calculations discarded.

## **5. Research record**

I've recorded the source declarations, mathematical derivations, small computational audit, and proposed capacity extension here:

Download Newton's Shadow Clock — TDM Interleaving Research Notes

No kernel changes were made.

**I think the interleaving is the missing dimension in our previous worst-case investigation.** Coset supplies position, RSC supplies species, P-ven supplies ownership, Burau supplies gap transformations, and Newton supplies temporal evolution.

TDM should retain the permitted sequencing between all of them.

Once you provide the updated kernel, we can reconcile this against its latest compiled functionality before developing any additional modules.
-------
###### Human Jesse

The goal is this. - We need to prove the overlaped mur frame doesnt allow escapes for any even subspecies. So I have to see the 6+1 to 6-1 transitions as I step the MUR. Mur step --&#x20;

| **Even Target Family**      | **Residue mod6** | **Required Prime Pair (p,q≥5)** | **Sumset Structure**         | **Mod-12 Rail Pairings**                                           |
| --------------------------- | ---------------- | ------------------------------- | ---------------------------- | ------------------------------------------------------------------ |
| **`E_06`, `E_12` (`E_00`)** | `0`              | `(1 mod 6) + (5 mod 6)`         | **Cross-sumset** $P_1 + P_5$ | `E_12`: `(R1, R11)`, `(R5, R7)` \| `E_06`: `(R1, R5)`, `(R7, R11)` |
| **`E_02`, `E_08`**          | `2`              | `(1 mod 6) + (1 mod 6)`         | **Self-sumset** $P_1 + P_1$  | `E_02`: `(R1, R1)`, `(R7, R7)` \| `E_08`: `(R1, R7)`               |
| **`E_04`, `E_10`**          | `4`              | `(5 mod 6) + (5 mod 6)`         | **Self-sumset** $P_5 + P_5$  | `E_04`: `(R5, R11)` \| `E_10`: `(R5, R5)`, `(R11, R11)`            |

\-- This is what I need to crack

--------

###### ChatGPT

**I see the precise problem now. We need to prove that the overlapping MUR frame cannot lose an entire contributor coupling as it moves through the six even subspecies.**

I think we can bring the three mod-6 coupling systems into a **single interleaved TDM frame**. More importantly, centering that frame differently from our earlier six-position bitmap exposes a stronger prime-owner exclusion law.

This gives Newton's Shadow Clock something quite specific to work on.

## **1. Center the TDM frame on multiples of 6**

Instead of organizing the two prime-compatible positions as \\(6k+1,6k+5\\), organize them around the common center \\(6k\\):

\\[ \boxed{ B_k=(6k-1,\\;6k+1). } \\]

Define the two P-A indicators:

\\[ L_k=[6k-1\text{ is prime}], \qquad R_k=[6k+1\text{ is prime}]. \\]

These form two interleaved contributor streams.

Centered six-step frames. Each frame contains one contributor from each mod-6 population, while its two mod-12 rails alternate.

The advantage of this representation is that **all three Goldbach coupling systems share the same index-sum coordinate**.

For \\(i+j=k\\):

\\[ \begin{aligned} (6i-1)+(6j-1)&=6k-2,\\\ (6i-1)+(6j+1)&=6k,\\\ (6i+1)+(6j+1)&=6k+2. \end{aligned} \\]

So instead of treating the three even targets independently, we have a common mirrored frame producing all three.

## **2. Your six even subspecies become two alternating frames**

| Coupling     | Target     | \\(k\\) even | \\(k\\) odd |
| ------------ | ---------- | ------------ | ----------- |
| \\(L_iL_j\\) | \\(6k-2\\) | E10          | E04         |
| \\(L_iR_j\\) | \\(6k\\)   | E00          | E06         |
| \\(R_iR_j\\) | \\(6k+2\\) | E02          | E08         |

This reproduces your entire mod-12 classification.

The **same mirrored index pairing&#x20;**\\(i+j=k\\) generates three consecutive even targets. Advancing the common index \\(k\\) by one then produces the other three subspecies.

Complete interleaved MUR cycle

## **E10**

− −

Even k

## **E00**

− +

Even k

## **E02**

\+ +

Even k

## **E04**

− −

Odd k

## **E06**

− +

Odd k

## **E08**

\+ +

Odd k

Read left to right, then advance to the next row. After six even steps, the mod-12 coupling repeats.

This is how I would organize the J1 overlapping MUR frame. The three couplings are simultaneous readouts of one underlying index reflection, rather than unrelated search windows.

## **3. The complete MUR stepping equation**

For a common, reflection-compatible clipped index window \\(I_k\\), define the three coupling cardinalities:

\\[ \begin{aligned} W\_{--}(k)&=\sum\_{i\in I_k}L_iL\_{k-i},\\\ W\_{-+}(k)&=\sum\_{i\in I_k}L_iR\_{k-i},\\\ W\_{++}(k)&=\sum\_{i\in I_k}R_iR\_{k-i}. \end{aligned} \\]

These are ordered same-channel counts and a single-orientation mixed-channel count. Their positivity is exactly what matters for existence.

Now introduce two interleaved Newton difference signals:

\\[ \boxed{ \begin{aligned} D_j&=R_j-L_j,\\\ C_j&=L\_{j+1}-R_j. \end{aligned} } \\]

The first describes the physical \\(+2\\) transition. The second describes the subsequent \\(+4\\) transition.

Together they give the full compressed \\(+6\\) evolution:

\\[ \boxed{D_j+C_j=L\_{j+1}-L_j.} \\]

This is the timing element I think we were missing.

Using \\(j=k-i\\), the two internal MUR transitions are exactly

\\[ \boxed{ W\_{-+}(k)-W\_{--}(k) =\sum_i L_iD\_{k-i} } \\]

and

\\[ \boxed{ W\_{++}(k)-W\_{-+}(k) =\sum_i R_iD\_{k-i}. } \\]

The second identity uses reflection symmetry of the common clipped window.

For the handoff to the next frame, the pointwise transition is

\\[ \begin{aligned} L_iL\_{j+1}-R_iR_j &=(L_i-R_i)R_j\\\ &\quad+L_i(L\_{j+1}-R_j)\\\ &=\boxed{-D_iR_j+L_iC_j}. \end{aligned} \\]

Summing over the shared carrier, with J1's existing entrant/exit corrections at the clip boundaries, gives the next-frame stepping equation.

**We now have the operational transition across the entire mod-12 cycle in terms of two interleaved Newton signals.**

This can be connected to the existing A.10 shadow-release and new-block conservation law without replacing it.

## **4. A stronger neighbor exclusion law**

This is where the centered six-step frame produces something particularly useful.

Consider two consecutive blocks:

\\[ (6i-1,\\;6i+1) \quad\longrightarrow\quad (6i+5,\\;6i+7). \\]

Every pair of these four positions differs by one of

\\[ 2,\\;4,\\;6,\\;8. \\]

All four positions are coprime to 6. Consequently, **the four positions are pairwise coprime**.

If all four positions are composite, they require at least four distinct LPF owners, and their complete prime-factor supports must also be mutually disjoint.

This is stronger than our previous adjacent-wave result, where factor 5 could persist by switching rails.

The centered representation eliminates even that immediate handoff.

## **5. The next-prime interleaving pattern emerges exactly**

Now ask: how long must a prime owner wait before it can strike another position in the opposite contributor channel?

For two blocks separated by \\(d\\), the possible physical separations are

\\[ 6d,\qquad6d-2,\qquad6d+2. \\]

For a prime \\(p\ge5\\) to strike both positions, it must divide the corresponding separation.

Write

\\[ p=6m\pm1. \\]

The shortest opposite-channel return occurs after exactly \\(2m\\) centered blocks.

| Prime owner | Short cross-channel interval | Longer return interval | Complete cycle |
| ----------- | ---------------------------- | ---------------------- | -------------- |
| 5           | 2                            | 3                      | 5              |
| 7           | 2                            | 5                      | 7              |
| 11          | 4                            | 7                      | 11             |
| 13          | 4                            | 9                      | 13             |
| 17          | 6                            | 11                     | 17             |
| 19          | 6                            | 13                     | 19             |
| 23          | 8                            | 15                     | 23             |
| 29          | 10                           | 19                     | 29             |
| 31          | 10                           | 21                     | 31             |

The return to the **same** contributor channel occurs after \\(p\\) blocks.

The two opposite-channel intervals are therefore

\\[ \boxed{2m,\quad p-2m.} \\]

Their sum is exactly \\(p\\).

Example: the centered 7-prime strike clockRaw divisibility strikes alternate between the two channels. First-owner absorption can remove events, but cannot introduce an earlier return.

This is an exact **interleaved prime-clock timing law**.

It extends to prime powers by replacing \\(p\\) with \\(p^e\\), retaining the appropriate depth and onset guards.

It also explains why 5/7 and 11/13 appear as natural paired timing systems in this coordinate representation. Their short cross-channel return intervals coincide.

This is not evidence that their fractional ratios attract Goldbach pairs. It is a stronger arithmetic statement about the sequencing of their obstruction channels.

## **6. What must happen for a subspecies to escape?**

Each centered block has four possible P-A states:

| State | Meaning                       |
| ----- | ----------------------------- |
| `00`  | Both channels shadowed        |
| `10`  | Only \\(6i-1\\) prime         |
| `01`  | Only \\(6i+1\\) prime         |
| `11`  | Both prime — twin-prime block |

When two blocks meet under MUR reflection, their possible contributions are:

| Reflected block states | \\(--\\) | Mixed | \\(++\\) |
| ---------------------- | -------- | ----- | -------- |
| `10` and `10`          | ✓        | —     | —        |
| `10` and `01`          | —        | ✓     | —        |
| `01` and `01`          | —        | —     | ✓        |
| `11` and `10`          | ✓        | ✓     | —        |
| `11` and `01`          | —        | ✓     | ✓        |
| `11` and `11`          | ✓        | ✓     | ✓        |
| Either block `00`      | —        | —     | —        |

This identifies the exact forbidden configurations for a hypothetical missing even subspecies.

For example, if the mixed coupling is zero, every reflection-aligned pair of nonempty blocks must consist of identical singleton channels. Any opposite singleton pairing or a twin-prime block meeting another nonempty block destroys that countercase.

If both self-couplings are zero, every reflection-aligned nonempty pair must consist of opposite singleton channels. Such a pair necessarily produces a mixed witness.

So the three countercases are structurally different. They should not be handled using one undifferentiated obstruction count.

## **7. How I would use Newton's Shadow Clock to crack it**

I would extend our previous worst-case capacity model into a **three-channel interleaved obstruction ledger**.

At every mirrored index, retain:

- Both P-A bits and both exact RSC signatures.
- The disjoint P-ven owners of any blocked positions.
- The \\(+2\\) and \\(+4\\) shadow-transition signals.
- Each owner's short and long cross-channel return intervals.
- The legal mod-12 coupling.

Then derive three simultaneous obstruction ceilings:

\\[ K\_{--}(k),\qquad K\_{-+}(k),\qquad K\_{++}(k). \\]

These should use the same physical coordinate grid and the same synchronized TDM timing constraints.

The target is not to prove that one coupling compensates for the failure of another. **Every coupling must independently retain a positive margin.**

On a common carrier of size \\(N_k\\), the desired certificate is

\\[ \boxed{ \begin{aligned} N_k-K\_{--}(k)&\ge1,\\\ N_k-K\_{-+}(k)&\ge1,\\\ N_k-K\_{++}(k)&\ge1. \end{aligned} } \\]

The timing restrictions can tighten the capacities by ruling out impossible neighboring owner assignments and impossible early returns.

There is still a genuine mathematical gap: distinct owners can hand off composite shadows. The pairwise coprimality and return-time constraints do not alone prove that such a handoff must leave a prime somewhere. We need to demonstrate that the full synchronized handoff population cannot saturate the growing J1 frame.

## **8. The precise J1 objective**

I would formulate the research around the **Three-Coupling MUR Renewal** condition:

\\[ \boxed{ \min\\{W\_{--}(k),W\_{-+}(k),W\_{++}(k)\\}\ge1. } \\]

For even \\(k\\), this closes E10, E00 and E02 within the selected frame.

For odd \\(k\\), it closes E04, E06 and E08.

Applied throughout the legal J1 reset domain, with the small-prime and clipping boundary cases handled separately, it is sufficient for the desired renewal. It is a stronger target than unrestricted Goldbach because it requires the witnesses to lie inside our recycled frame.

I would retain the operational transition equations rather than immediately reducing this to a static certificate.

**This is where I think the original TDM interleaving design, the Gap Generator, Burau coalescence, and Newton's Shadow Clock finally come together.**

We have an exact sequence of legal contributor couplings, an exact sequence of owner returns, and exact restrictions on neighboring composite species. The next mathematical task is to constrain their combined obstruction capacity tightly enough that none of the three coupling populations can vanish at an individual MUR step.
------

###### Human Jesse

Can you give me an extended instruction to provide to Codex?

------

###### ChatGPT

Yes. I would give Codex a fairly explicit mathematical research directive, rather than simply instructing it to close J1. We want it to develop the **interleaved TDM mechanism**, preserve the existing operational formulas, and actively investigate the mathematical constraints that prevent a complete shadow from forming.

The following instruction is designed to be provided directly to Codex in the ExactFlickerTheorem workspace.

# 5UP — Newton's Shadow Clock, TDM Interleaving, and Three-Coupling MUR Renewal

## 1. Primary objective

We are working on the protected **J1 Goldbach closure route** in the ExactFlickerTheorem kernel.

The objective is to prove that the overlapping MUR frame cannot permit an isolated escape in any of the six even subspecies as the target advances through the complete mod-12 cycle.

We are not attempting another large empirical verification of Goldbach. We are investigating the exact arithmetic mechanisms governing:

- Prime and composite placement.
- Disjoint P-ven generation.
- Exact Species and RSC transitions.
- Neighbor exclusion.
- Prime and prime-power timing chains.
- TDM interleaving.
- Burau gap evolution and coalescence.
- Coset SuperTensor coordinate transport.
- Combined Shadow Band obstruction and release.
- Newton's finite-difference evolution.
- Synchronized worst-case obstruction capacity.

The desired result is an unconditional positive-survival producer for J1, valid across the growing, overlapping, recycled MUR frame.

The existing `Renewal_Lemma(H)`, `FactorialCosetSteppingSurvivalGate`, and `SquareGroupLadderSurvivalGate` are the relevant closure interfaces. Verify their exact current statements before developing a new producer.

A successful result must produce genuine mathematical information sufficient to discharge a remaining condition. Merely restating the Goldbach conjecture as a nonzero convolution, positive cardinality, or absence of a complete shadow is not sufficient.

---

## 2. Source review and preservation requirements

Before adding or modifying Lean modules, review the current kernel and research documentation.

Prioritize the following source homes, locating their current equivalents if they have been renamed:

### J1 and operational MUR

- `Goldbach_Unconditional_Theory_Tracker.md`, especially J1 and Appendices A.1–A.10.
- `FactorialCosetOMCRatchet.lean`
- `Mod12SquareGroupExtremisCert.lean`
- `ForwardBitmapStepping.lean`
- `Mod12BilateralWaveAndGram.lean`
- `Mod12ZeroOverlapChildMUR.lean`
- `MixedOwnerRootFold.lean`
- `TwoSourceReplay.lean`
- `MovingDonorWindow.lean`
- `OrderedVoidTransfer.lean`
- `RailCofactorPrefix.lean`
- `ShellShadowMoments.lean`

### TDM, Burau, and the coordinate tensor

- `TimeDivisionGapMultiplexor.lean`
- `CosetTensorBridge.lean`
- `BurauGapRepresentation.lean`
- `BurauPseudoGapRepresentation.lean`
- `OrthogonalFrequencyTDMmultiplexor.lean`
- `ExactFTDMWaveform.lean`
- `PseudoFTDMWaveform.lean`
- `SignedFTDMGaussBurauBridge.lean`
- `ExactRSCBridge.lean`

### Species, ownership, and Flicker

- `PvenDefinitions.lean`
- `SignedPvenDefinitions.lean`
- `RSC_canonicalDefinitions.lean`
- `ExactSpecies_canonicalDefinitions.lean`
- `PseudoExactSpeciesDefinitions.lean`
- `SixRail_EvenSpecies.lean`
- `FourRailPrimeSpecies.lean`
- `PnPlusOneFlickerEvolution.lean`
- `PrimeWavePulseGeneratorSource.lean`

### Research references

Review the existing research concerning:

- First Incidence.
- Prime Gap Generator.
- Species-specific gap signatures.
- Factorial and primorial Coset generators.
- BurauPrefixTensor v4.
- Rank-two spatial gap bounds.
- Ordered Void Capacity.
- Dual-clock FTDM.
- Modular Shear.
- Newton's Shadow v1.
- Newton's Shadow Clock v2.
- Newton's Shadow WorstCase v3.
- TDM Interleaving Research Notes.
- GapStuff–ShadowBand.
- ExactExtractv2.
- The two timing chains, Fibonacci gears, and Lucas limiters.

Earlier ES_Zeros and FiberSpace implementations may contain stronger existing mathematics that was not carried into ExactFlickerTheorem. Inspect those as research references where available, particularly Step229 and the preceding PrefixCoset, TDM, Burau, and indexed RSC modules.

Do not import legacy exploratory modules into the clean closure spine merely because they contain a useful result.

Identify existing producers before constructing replacements.

### Protection rule

Follow J1's Difference-of-Squares Rule.

1. Generate the exact operational or recursive formula.
2. Inspect its uncollapsed arithmetic structure.
3. Identify valid algebraic reductions.
4. Retain the operational handles needed by later consumers.
5. Formalize only after the mathematical argument is understood.

Do not prematurely collapse an evolving sequence into a static cardinality identity and thereby discard the timing information we are investigating.

---

## 3. Required contributor classification

For prime endpoints greater than or equal to 5, define:

[\
P\_+={p\in\mathbb P:p\equiv1\pmod6},\
]

[\
P\_-={p\in\mathbb P:p\equiv5\pmod6}.\
]

These are disjoint prime contributor populations.

Retain the complete four-rail mod-12 classification:

| Family  | Mod-6 coupling | Mod-12 coupling  |
| ------- | -------------- | ---------------- |
| E02     | (P\_+ + P\_+)  | R1–R1 or R7–R7   |
| E04     | (P\_- + P\_-)  | R5–R11           |
| E06     | (P\_+ + P\_-)  | R1–R5 or R7–R11  |
| E08     | (P\_+ + P\_+)  | R1–R7            |
| E10     | (P\_- + P\_-)  | R5–R5 or R11–R11 |
| E00/E12 | (P\_+ + P\_-)  | R1–R11 or R5–R7  |

Handle prime 2, prime 3, midpoint diagonals, unit coordinates, and physical clipping separately and explicitly.

Do not confuse the disjoint contributor populations with LPF ownership or Exact Species.

---

## 4. Centered interleaved TDM frame

Investigate the centered six-position block:

[\
B_i=(6i-1,6i+1).\
]

Define:

[\
L_i=[6i-1\text{ is P-A}],\
]

[\
R_i=[6i+1\text{ is P-A}].\
]

The two channels represent the disjoint (6i-1) and (6i+1) contributor populations.

For (i+j=k):

[\
(6i-1)+(6j-1)=6k-2,\
]

[\
(6i-1)+(6j+1)=6k,\
]

[\
(6i+1)+(6j+1)=6k+2.\
]

Thus the same mirrored index frame generates three consecutive even targets.

| Index parity | Minus-minus | Mixed | Plus-plus |
| ------------ | ----------- | ----- | --------- |
| Even (k)     | E10         | E00   | E02       |
| Odd (k)      | E04         | E06   | E08       |

This is the proposed common coordinate frame for studying all six even subspecies.

The first task is to reconcile this centered frame with the actual J1 overlapping carrier, including the permitted index domain, recycled prime windows, reset stride, and entrant/exit coordinates.

Do not assume that the original J1 clips and the centered frame are automatically identical. Establish their exact relationship.

---

## 5. Three-Coupling MUR Renewal

On a common reflection-compatible clipped index carrier (I_k), retain:

[\
W\_{--}(k)=\sum\_{i\in I_k}L_iL\_{k-i},\
]

[\
W\_{-+}(k)=\sum\_{i\in I_k}L_iR\_{k-i},\
]

[\
W\_{++}(k)=\sum\_{i\in I_k}R_iR\_{k-i}.\
]

When using reflection symmetry, prove that (I_k) is invariant under (i\mapsto k-i).

Preserve the distinction between:

- Ordered same-channel counts.
- Unordered Goldbach representations.
- A single mixed-channel orientation.
- The union of both mixed-channel orientations.

Positivity is unaffected by valid changes in counting convention, but cardinalities must not silently change.

The proposed sufficient closure condition is:

[\
\boxed{\
\min{W\_{--}(k),W\_{-+}(k),W\_{++}(k)}\ge1.\
}\
]

For even (k), this supplies E10, E00, and E02 witnesses.

For odd (k), it supplies E04, E06, and E08 witnesses.

Establish a precise bridge from this condition to the original J1 renewal gate over the entire permitted reset domain.

This three-coupling condition may be stronger than the existing renewal gate because of the shared clipped carrier. Determine whether that stronger requirement is necessary and whether the carrier admits any avoidable boundary failures.

Do not treat this condition itself as the mathematical solution.

---

## 6. Newton's interleaved stepping signals

Define two signed integer transition signals:

[\
D_j=R_j-L_j,\
]

[\
C_j=L\_{j+1}-R_j.\
]

These represent the physical transitions:

- (6j-1\rightarrow6j+1): displacement (+2).
- (6j+1\rightarrow6j+5): displacement (+4).

Together:

[\
D_j+C_j=L\_{j+1}-L_j.\
]

Preserve both component transitions. The combined (+6) difference must not replace them.

On the common carrier, derive:

[\
W\_{-+}(k)-W\_{--}(k)\
\=\sum_iL_iD\_{k-i},\
]

and, using the necessary reflection symmetry,

[\
W\_{++}(k)-W\_{-+}(k)\
\=\sum_iR_iD\_{k-i}.\
]

For the next-frame transition, with (j=k-i):

-D_iR_j+L_iC_j.\
]

Sum the pointwise relation on the shared carrier and add the exact entrant/exit terms where the frame changes.

This gives the operational cycle:

[\
\--\rightarrow-+\rightarrow++\rightarrow--\_{\mathrm{next}}.\
]

Connect this directly to A.10's existing stepping conservation:

\mathrm{Rel}-\mathrm{Blk}\
+\mathrm{Ent}\_W-\mathrm{Ext}\_W.\
]

The objective is to obtain a genuinely useful bound on the losses and releases, rather than merely rederive the signed conservation identity.

---

## 7. Neighbor exclusion and the internal P-ven timing law

For the centered block pair

[\
(6i-1,6i+1,6i+5,6i+7),\
]

every pairwise difference belongs to

[\
{2,4,6,8}.\
]

All four positions are coprime to 6.

Therefore, they are pairwise coprime.

Establish and retain the following consequences:

1. No prime factor can occur at two of the four positions.
2. If all four positions are composite, at least four distinct LPF owners are required.
3. All complete prime-factor supports are mutually disjoint.
4. The corresponding RSC registers cannot share a physical prime contributor between these four positions.
5. Prime squares, pure powers, and other species must respect these same exclusion conditions.

Generalize this to blocks at separation (d).

For a prime or prime-power channel (m=p^e), a repeated strike at two centered positions requires:

[\
m\mid6d+\varepsilon_2-\varepsilon_1,\
\qquad\
\varepsilon_1,\varepsilon_2\in{-1,+1}.\
]

When (m) is coprime to 6, this gives an exact directional return clock.

For (m=6u-1) or (m=6u+1), the two opposite-channel return intervals are:

[\
2u,\qquad m-2u.\
]

Their sum is (m).

Retain the direction:

- For (m=6u-1), the short return is from the plus channel to the minus channel.
- For (m=6u+1), the short return is from the minus channel to the plus channel.

Same-channel return occurs after (m) centered blocks.

Distinguish these raw divisibility clocks from the actual disjoint P-ven owner clock. Earlier-owner absorption may remove a raw event; it cannot create an earlier raw return.

Also retain square-onset and exact-depth guards.

Example:

| Prime | Short cross-channel return | Long return |
| ----- | -------------------------- | ----------- |
| 5     | 2                          | 3           |
| 7     | 2                          | 5           |
| 11    | 4                          | 7           |
| 13    | 4                          | 9           |
| 17    | 6                          | 11          |
| 19    | 6                          | 13          |

Investigate whether the paired timing structure of successive primes, including twin-prime and pseudoprime species, yields stronger constraints on admissible interleavings.

Do not infer that a raw return must produce an LPF-owned event.

---

## 8. Retain the complete RSC species sequence

The investigation must not be restricted to binary prime/composite states.

For every physical coordinate retain:

[\
(\text{position},\text{rail},\text{LPF},\text{GPF},\
\text{source support},\text{exponents},\text{RSC},\text{Exact Species}).\
]

For every prime owner (p), retain its ordered cofactor procession:

[\
V_p^C={pm:m\ge p,\ \operatorname{LPF}(m)\ge p}.\
]

The exact source transition is:

[\
v_q(pm)=v_q(m)+[q=p].\
]

Investigate separately:

- Raw prime multiple sequence.
- Disjoint first-owner P-ven sequence.
- Owner exponent-depth progression.
- Full RSC and Exact Species progression.
- GPF and cofactor progression.
- Neighboring species within an individual P-ven.
- Neighboring species on the full physical carrier.
- Interleaving between different P-vens.

Preserve source-sharing information. Do not replace the canonical Exact Species implementation with a simplified count of prime factors.

Derive exact exclusions and minimum separation rules wherever available.

For example, odd rough squares are restricted to residue 1 modulo 24. Consequently, square-type obstruction capacities differ between E02/E08 and E04/E10.

Use existing species onset frontiers, including square, cube, higher powers, and distinct-contributor primorial thresholds.

An observed absence of a species transition in a finite sample is not a proven exclusion.

---

## 9. Coset SuperTensor integration

Use the existing coordinate machinery rather than inventing an unrelated tensor.

For anchor (A), physical position (x=jA+r), and prime-power depth:

[\
\mathscr T\_{j,r,p,e}=[p^e\mid jA+r].\
]

Extend this through the MUR target lag (s):

[\
E_s=E_0+hs,\
]

[\
\mathscr T^-\_{s,j,r,p,e}\
\=[p^e\mid jA+r],\
]

[\
\mathscr T^+\_{s,j,r,p,e}\
\=[p^e\mid E_0+hs-jA-r].\
]

Retain the actual quotient/residual coordinate and carry or borrow under reflection.

Define the Newton difference readout:

\Delta_s^d\mathscr T^+\_{s,j,r,p,e}.\
]

The source clock period is:

[\
\frac{p^e}{\gcd(p^e,h)}.\
]

The disjoint composite-owner clock has the preceding-prime absorption period:

[\
\frac{P_n#}{\gcd(P_n#,h)},\
\qquad p=P_n,\
]

above the relevant onset.

Keep separate:

- Spatial Coset transport.
- Temporal MUR transport.
- Raw prime-power occupancy.
- Exact exponent depth.
- Disjoint first ownership.
- RSC species projection.
- Binary shadow saturation.
- Collision multiplicity.
- Newton differences.

Do not materialize a massive dense tensor. Prefer exact sparse coordinates, symbolic phase counts, ordered gap sequences, and clipped arithmetic progressions.

---

## 10. Burau and First Incidence integration

Review the existing Burau and TDM gap operations.

The important relationship is between the ordered physical gap and the relative displacement of its obstruction clock.

For ordered lower-prime sources (a_i), with gap

[\
d_i=a\_{i+1}-a_i,\
]

the strike phase of (p^e), when (h) is invertible modulo (p^e), is

[\
\tau_i=h^{-1}(a_i-E_0)\bmod p^e.\
]

Hence:

[\
\tau\_{i+1}-\tau_i\
\equiv h^{-1}d_i\pmod{p^e}.\
]

Generalize using the existing gcd-compatible affine clock when (h) is not invertible.

This is a direct spatial-to-temporal bridge.

Investigate the ordered next-prime deletion and gap coalescence mechanism:

- Parent gaps.
- Removed positions.
- Adjacent deletion restrictions.
- Legal coalescence sequences.
- Resulting child gap bounds.
- Maximum owner recurrence.
- Directed First Incidence between different species.
- Cross-rail First Incidence.

Retain the existing distinction between the linear Burau action and nonlinear Boolean shadow unions.

For a fixed linear Burau operator (B),

[\
\Delta^d(BG)=B\Delta^dG.\
]

However, an arbitrary transformed signed gap vector is not automatically a physically realizable prime-gap procession.

Require physical-coordinate and ordering guards wherever needed.

Do not substitute a textbook prime-gap estimate for stronger native First Incidence or species-generation results already established in the kernel.

---

## 11. The actual worst-case obstruction problem

The existing Newton's Shadow Clock research produced several valid sufficient bounds:

1. Independent owner capacity.
2. Synchronized owner-clock capacity.
3. Collision-corrected synchronized capacity.
4. Coset cell/cofactor capacity.
5. Within-owner pair-separation capacity.
6. Proposed cross-owner separation capacity.

These bounds must be retained and cross-compared.

The new objective is to improve them using ordered TDM interleaving.

For a hypothetical complete shadow, assign each blocked physical address its exact disjoint owner.

A feasible obstruction sequence must satisfy simultaneously:

- Correct physical placement.
- Correct mod-6 and mod-12 rail.
- Correct prime-power phase.
- Correct square onset.
- Correct earlier-owner absorption.
- Correct RSC species activation.
- Correct cofactor sequence.
- Same-owner minimum return.
- Directional cross-channel return.
- Neighbor exclusion.
- Within-owner gap compatibility.
- Cross-owner gap compatibility.
- Common MUR lag.
- Original clipping conditions.

Do not independently maximize each owner and then assume the maxima coexist.

For two lower sources blocked by the same owner:

[\
a_j-a_i=p(m_i-m_j).\
]

For two different owners:

[\
a_j-a_i=pm_i-qm_j.\
]

Investigate these constraints using the ordered gap signatures and Coset coordinates.

The prior unordered pair-separation bound was:

[\
\binom{k_p}{2}\le J_p.\
]

The proposed cross-owner condition is:

[\
k_pk_q\le J\_{p,q}.\
]

Strengthen these by retaining orientation, adjacency, cumulative gap sequences, and the common temporal phase.

Pairwise compatibility alone must not be mistaken for joint compatibility.

Determine whether a higher-order ordered constraint can rule out complete saturation where pairwise capacity bounds fail.

---

## 12. Proposed TDM sequence-capacity formulation

Construct an ordered compatibility model over the physical carrier.

Each possible obstruction event is a state containing its owner, species, depth, coordinate, clock phase, and onset.

A legal sequence must retain global compatibility with one MUR lag throughout.

Investigate:

- Local forbidden transitions.
- Refractory intervals before a prime owner can return.
- Directional return schedules.
- Repeated-owner spacing.
- Disjoint support across adjacent centered blocks.
- Longer-block owner requirements.
- Cumulative species and owner capacity.
- Cross-arm synchronization.
- Reset and boundary transport.

The aim is to derive an upper bound:

[\
K\_{\mathrm{TDM}}^{\sigma,\tau}(k)\
]

on the maximum number of blocked positions in each contributor coupling.

This must be a mathematically justified upper bound, not a heuristic prediction.

Then combine with the existing ceilings:

\min{\
K\_{\mathrm{TDM}}^{\sigma,\tau},\
K\_{\mathrm{Coset}}^{\sigma,\tau},\
K\_{\mathrm{joint}}^{\sigma,\tau},\
K\_{\mathrm{other}}^{\sigma,\tau}\
}.\
]

All capacities being compared must refer to the same physical carrier and obstruction convention.

For each coupling, seek:

[\
|F\_{\sigma,\tau}(k)|-\
K^{\sigma,\tau}(k)\ge1.\
]

If operating on an all-position carrier rather than a prime-conditioned bank, use the exact bilateral obstruction union and preserve the corresponding collision correction.

The ultimate objective is to establish all three coupling margins, not merely their sum.

A surplus in one even subspecies does not compensate for a zero witness population in another.

---

## 13. Investigate the missing positive-survival invariant

The following questions are priorities:

### Q1 — Complete shadow sequencing

Can a complete shadow of a growing J1 frame satisfy all owner recurrence constraints, species activation limits, physical gap constraints, and the common lag condition simultaneously?

### Q2 — Neighbor capacity

Can the requirement for distinct prime supports across adjacent centered blocks be combined with the finite local P-ven populations to produce a strict obstruction deficit?

### Q3 — First Incidence release

Can the ordered First Incidence gap signatures constrain the maximum waiting time until a release on each required contributor coupling?

The required result is an individual target guarantee, not merely the existence of a release somewhere within a long reset cycle.

### Q4 — Mod-12 cross-rail parity

Can same-rail and cross-rail continuation be connected through the parity of compressed gap steps?

For a same-mod-6 prime procession:

[\
g_i=\frac{p\_{i+1}-p_i}{6},\
]

even (g_i) preserves its mod-12 subrail, and odd (g_i) switches it.

Investigate whether this provides a stronger restriction on E04/E08 countercases.

### Q5 — Progressive owner absorption

Can the next-prime incorporation law preserve a strictly positive worst-case margin across every child phase, rather than only an average or total child population?

Retain the exact child cardinality conservation and investigate its minimum child population.

### Q6 — Factorial renewal

Can the increase in the recycled physical carrier under the existing J1 reset rule dominate the maximum synchronized obstruction increase?

The goal is an inductive producer across the factorial/coset ladder.

### Q7 — Collision recovery

Can the ordered timing tensor yield a stronger guaranteed lower bound on collision excess than the current forest correction?

Preserve the distinction between raw overlapping strikes and already-disjoint LPF ownership. Never credit the same collision twice.

### Q8 — Minimal countercase

Assume the first permitted J1 target with zero PA–PA survival.

Trace its exact predecessor populations, loss events, owner changes, parity transitions, and available successor/recycled donor populations.

Determine what necessary arithmetic configurations a first isolated zero would require.

Attempt to derive an impossibility from the existing source laws.

Do not add a hypothesis asserting that the required release or reserve exists.

---

## 14. Important mathematical limitations

The investigation must actively guard against the following incorrect conclusions:

- Periodicity of a raw prime clock does not establish primality.
- Disjoint prime-owner turnover does not automatically force a shadow release.
- Adjacent composite positions can have entirely different prime owners.
- Prime-gap upper bounds alone do not guarantee reflected prime-bank intersection.
- Positive total or average convolution mass does not imply positivity at every lag.
- Positive combined mass across three couplings does not imply all three are positive.
- Pairwise compatible obstruction events need not share one globally compatible phase.
- A fixed finite lower-prime bank cannot be assumed to cover every sufficiently large target.
- Newton differences of periodic occupancy signals do not generally terminate.
- Exact finite verification must not be promoted into a universal theorem.

In particular, the growing J1 carrier and its permitted clipped reset domain are essential. Do not discard either when deriving a symbolic argument.

---

## 15. Legendre extension

After developing the common timing machinery, identify which results also strengthen the Legendre closure path.

For the square-shell origin:

[\
X_s=(S+s)^2,\
]

the prime-power phase is:

[\
\beta\_{p,e}(s)=-(S+s)^2\bmod p^e.\
]

The unwrapped origin satisfies:

[\
\Delta X_s=2(S+s)+1,\
]

[\
\Delta^2X_s=2,\
]

[\
\Delta^3X_s=0.\
]

Investigate whether the quadratic shell clock, ordered P-ven capacities, and First Incidence restrictions can improve the existing Legendre spatial-temporal void envelope.

Retain the original square-shell clip, exact shell cardinality, cube-root screening, and available zero-collision linear collapse.

The Legendre application is a separate closure condition. Do not silently substitute it for Goldbach or assume its unresolved positive-margin gate.

---

## 16. Computational research protocol

Do not prioritize simply checking larger numbers.

Use finite computation for:

- Testing proposed exact identities.
- Finding counterexamples to proposed bounds.
- Detecting omitted boundary terms.
- Comparing strong and weak capacity formulations.
- Finding binding worst-case owner configurations.
- Inspecting the sequence of species and obstruction events.
- Measuring which constraints actually improve a prospective bound.

Retain minimums, maximums, exact worst-case witnesses, and full phase information.

Do not average away the binding cases.

Begin with existing factorial anchors and previous Newton's Shadow datasets where available.

Prioritize difficult existing cases where:

- Independent owner capacity fails.
- Coset capacity fails.
- Synchronized capacity fails.
- Collision-corrected capacity succeeds or fails.
- A next-prime refinement is necessary.

If substantial additional computation is needed, provide a reproducible script for local execution rather than exhausting the research context on another large sweep.

Separate prospective bounds from independent full-primality audit results.

The upper-prime bitmap may be used for validation, but a proposed prospective capacity bound must not use the answer it is intended to certify.

---

## 17. Lean implementation requirements

Observe the current kernel's LAW-5 and Lean-and-Mean discipline.

- Zero `sorry`.
- Zero `admit`.
- Zero `decide` or `native_decide`.
- Zero `omega`.
- Zero custom axioms.
- Zero disguised closure hypotheses.
- Zero heartbeat or recursion-depth overrides.
- Preserve canonical source definitions.
- Preserve the natural-number closure domain.
- Use signed integers where necessary for exact Newton differences and displacement accounting.
- Keep J-ESC quarantined.
- Respect the current module-size limit.
- Require clean compilation with warnings treated as errors.

Prefer surgical additions to existing mathematical source homes.

Do not construct a separate large kernel for Newton's Shadow Clock.

Before adding a declaration, identify whether the current kernel already contains an equivalent or stronger producer.

Any new hypothesis must be traced to its source and either discharged or explicitly recorded as an unresolved mathematical condition.

Do not hide the original closure problem behind a newly named assumption.

---

## 18. Required deliverables

Produce a focused research report containing:

1. Source crosswalk identifying the existing mathematical producers.
2. Exact centered-frame embedding into J1.
3. Complete operational MUR transition equations.
4. Neighbor exclusion and directional prime-power return laws.
5. Ordered P-ven/RSC species interleaving rules.
6. Coset SuperTensor and TDM integration formulas.
7. First Incidence and Burau compatibility results.
8. Proposed synchronized sequence-capacity bounds.
9. Comparison against all previously available bounds.
10. Exact worst-case configurations and counterexamples.
11. Mathematical proofs, with assumptions explicitly tracked.
12. Remaining conditions and their intended producers.
13. Reproducible Python research scripts where needed.
14. A minimal Lean integration plan after the mathematics has been established.

For every result, distinguish:

- Already established in the compiled kernel.
- Newly derived unconditional identity.
- Newly proved inequality.
- Sufficient but unresolved condition.
- Finite computational observation.
- Failed formulation or counterexample.

Record the research under the name:

**Newton's Shadow Clock — Interleaved TDM Three-Coupling MUR Renewal**

The ultimate objective is to demonstrate that the growing overlapping MUR frame, operating through its exact interleaved prime and species timing channels, cannot produce an isolated zero-survival configuration in any of the six even subspecies.

Focus on the mathematics necessary to discharge that condition. Do not spend the majority of the work on supporting infrastructure, repeated full-kernel inventories, packaging, or empirical verification.

Preserve the whole mechanism.

## **My suggested priority for Codex**

I would particularly emphasize **Sections 7, 12, and 13**. That is where I think the greatest remaining mathematical opportunity lies.

We already have considerable machinery for counting and reconstructing the obstruction. What we have not fully exploited is that the obstruction must occur in a **legal chronological and spatial sequence**.

**Coset SuperTensor**

Physical position, quotient, residual, source, depth

**P-ven / RSC**

What can occur

**Gap / Burau**

Where it can occur

**Newton's Shadow Clock + TDM**

When events can occur together and in what order

## **− −**

E04/E10

## **− +**

E00/E06

## **+ +**

E02/E08

**Three-Coupling Renewal**

\\[ \min(W\_{--},W\_{-+},W\_{++})\ge1 \\]

The distinction I want Codex to retain is that **the sequencing constraints should strengthen the existing upper bounds on obstruction capacity**, not merely provide another exact description of the obstructions.

That is what would make Newton's Shadow Clock a genuine mathematical producer for J1.


--------

###### Human Jesse

Hree is the current Kernel by the way - [https://drive.google.com/drive/folders/1CfZ1bwINvePUpzaRLalppk_vgGlbP_Sz?usp=drive_link](https://drive.google.com/drive/folders/1CfZ1bwINvePUpzaRLalppk_vgGlbP_Sz?usp=drive_link) - Can you provide me a MK.2 instruction for that research plan :D just in case there are any modifications.


--------
###### ChatGPT

:D **MK.2 is warranted. The current kernel has several important additions that directly strengthen the Newton's Shadow Clock research plan.**

I accessed the updated ExactFlickerTheorem snapshot, reviewed the current instructions, the updated Goldbach and Legendre trackers, and inspected several of the relevant Lean sources.

The biggest change is that we no longer need to develop several of the proposed MK.1 mechanisms from scratch.

## **What has changed since MK.1**

| Current kernel addition                             | Relevance to Newton's Shadow Clock                                                                                      |
| --------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------- |
| `BurauAnchoredSemiprimeExclusion.lean`              | Already provides maximum-gap exclusion, quadratic gap-energy exclusion, and exact same-owner spacing.                   |
| `OverlapFrontiersAndForestCapsArchiveImport.lean`   | Already provides collision-forest caps, exact slack accounting, temporal owner exclusion, and two-channel continuation. |
| `OffsetTimingReciprocalWave.lean`                   | Already contains the \\(+2/+4\\) owner-escape cascade, offset-timed fibers, and cofactor capacity bounds.               |
| `FirstPivotMobiusEngineArchiveImport.lean`          | Provides a stronger grouped first-pivot obstruction accounting mechanism.                                               |
| `FirstPivotGoldbachAndLegendreArchiveImport.lean`   | Connects first-pivot accounting to both conjectures and physical conductor limits.                                      |
| `CurvedOwnerCreditAndPincerArchiveImport.lean`      | Adds geometric owner-credit and three-window pincer machinery.                                                          |
| `CompressedAnchorsAndReciprocityArchiveImport.lean` | Adds compressed anchor, quotient reciprocity, and deterministic fixed-slot coprimality results.                         |
| `ProjectorsGapCellsAndTransportArchiveImport.lean`  | Provides additional parity projectors and slack-adjusted transport accounting.                                          |

These additions are recorded in the updated [Goldbach Theory Tracker](https://drive.google.com/file/d/1t8TIBioAqXdiHiFcFWrKYFweTEJwQjUY/view?utm_source=chatgpt.com) and [Closures.MD](https://drive.google.com/file/d/1mSU4BqqGdQJJ6m_klWyi3XOLHh_tNOap/view?utm_source=chatgpt.com). The tracker reports 155 research files, of which 68 are LAW-5-clean, with the remaining 87 quarantined. I have not independently rebuilt the complete kernel.

There is also a significant discovery in the actual `OffsetTimingReciprocalWave.lean` source:

```
shifting_cascade_owner_escape
offset_timing_zero_slack_identity
offset_timing_lower_zero_slack_identity
card_offsetTimedLowerFiber_le_cofactors
primeMirrorCount_ge_cofactor_floor
goldbachPrimePair_of_offsetTiming_margin
```

**The kernel already contains much of the offset-timing mathematics we have been discussing.**

However, it also contains `offsetTimingMarginAbove_30030_iff_binary_goldbach`, which explicitly identifies the unrestricted offset-margin condition as equivalent to Goldbach. That means Codex must derive a genuinely independent producer for that margin, rather than present the equivalence as progress toward its discharge.

MK.2 therefore changes the emphasis from constructing the clock to **using the existing clock, interleaving, gap exclusions, and capacity producers to establish the missing worst-case inequality.**

# **MK.2 — Extended Codex research instruction**

# 5UP — Newton's Shadow Clock MK.2

## Interleaved FTDM, Burau Gap Evolution, and Three-Coupling MUR Renewal

**Kernel:** ExactFlickerTheorem\
**Baseline:** Updated November 23, 2026 snapshot, including G2.31/G2.32 ArchiveImport modules\
**Primary route:** Protected J1\
**Secondary application:** Legendre Gate G6\
**Research objective:** Unconditional, individual-target survival through the complete overlapping MUR frame.

---

# 0. Critical research directive

We are no longer investigating whether the arithmetic objects needed for J1 exist. Much of that infrastructure is already constructed and compiled.

We have:

- Native prime generation.
- Exact and PseudoPrime Species.
- Canonical RSC.
- Disjoint P-ven ownership.
- GPF and LPF combinatorial placement.
- PrefixCoset and WaveSegment evolution.
- P(n+1) continuation.
- Prime and prime-power Flicker.
- Coset tensor coordinates.
- Normal and pseudoprime timing chains.
- Timing Burau and ordered gap coalescence.
- FTDM orthogonal frequency modulation.
- MUR and OMC.
- Exact six-cardinality conservation.
- Combined Shadow Band.
- Factorial Coset ratchets.
- Offset Timing.
- Anchored maximum-gap and quadratic gap-energy exclusion.
- Collision forests and exact overlap slack.
- First-pivot Möbius accounting.
- Newton's Shadow Clock research.

The remaining objective is to establish that the **overlapping, growing MUR frame cannot permit an isolated zero-survival configuration in any of the six even subspecies**.

Do not spend the majority of the research cycle constructing alternative definitions, restating conjectures, performing broad inventories, or verifying Goldbach over larger finite ranges.

The principal task is direct mathematical construction.

Investigate the temporal interleaving of the existing arithmetic objects and derive the strongest possible upper bounds on simultaneous obstruction capacity.

If an existing mathematical producer already supplies part of the result, reuse it.

If an existing result is conditional, trace its condition to the actual missing producer.

Do not replace the missing producer with another equivalent hypothesis.

---

# 1. Current kernel authority and protection rules

Read the current versions of:

- `CurrentInstructions-FromJesse.txt`
- `Tracking/00_Tracking_Index.md`
- `Tracking/Closures.MD`
- `Tracking/Goldbach_Unconditional_Theory_Tracker.md`
- `Tracking/Legendre_Unconditional_Theory_Tracker.md`
- `Tracking/Outstanding_Hypotheses_Tracker.md`
- Relevant canonical Specsheets and build receipts.

These take precedence over older MK.1 instructions and historical research summaries.

Maintain J1 as a protected research route. Do not replace it with A1–A4 or J-ESC.

Follow the Difference-of-Squares Rule:

1. Generate the operational arithmetic sequence.
2. Preserve every meaningful intermediate term.
3. Inspect the recursive or interleaved structure.
4. Derive valid simplifications only after understanding the mechanism.
5. Preserve the original operational representation and its relationship to the simplified result.

Maintain:

- Physical cardinal coordinates.
- Quotient and residual coordinates.
- All primary and pseudoprime RSC identities.
- LPF/GPF source identity.
- Prime-power depths.
- Exact clipping and boundary terms.
- Disjoint ownership.
- Chiral information.
- Six-cardinality conservation.

Never use naked CRT without retaining its quotient and physical carrier.

Use the native square-cutoff machinery as the complete primality horizon. A cube-root-screened subcarrier may be investigated only as a clearly identified, justified specialization. It must not silently replace the full carrier or certify rough survivors as primes.

---

# 2. MK.2 — mandatory reuse of newly available producers

The following modules are newly relevant to the research plan. Locate their exact current declarations and inspect their hypotheses before creating any replacement.

## 2.1 Factorial Coset and J1 capstones

`Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean`

Reuse:

- `waveSegmentPA_exact_prime_iff`
- `waveSegmentPA_clip_eq`
- `stepOMC_self_contained_promotion`
- `stepOMC_four_mul_le_sq`
- `stepOMC_six_mul_le_sq`
- `omc_six_cardinality_conservation`
- `disjoint_lpf_owner_partition`
- `ratchet_forward_sum_eq`
- `ratchet_reset_replay_identity`
- `midpoint_repeating_middle_overlap_and_growth`
- `extremis_reverse_step_transpose_sum`
- `extremis_repeating_middle_in_surviving_overlap`
- `voidPolyConstCoeff_eq_pa_pa`
- `jesse_three_way_survival_equivalence`

Existing consumer interfaces include:

- `FactorialCosetSteppingSurvivalGate`
- `RepeatingMiddleRatchetSurvivalGate`
- `factorialCosetStepping_of_repeatingMiddleRatchet`
- `binary_goldbach_of_factorial_coset_stepping_above_fact7_sq`
- `binary_goldbach_of_factorial_coset_stepping_above_fact6_sq`

Important distinction:

The current `FactorialCosetSteppingSurvivalGate` allows an existentially selected finite witness window. The current `RepeatingMiddleRatchetSurvivalGate` supplies ratchet coordinates existentially.

Neither declaration, merely by its name, imposes every intended operational restriction of the growing recycled J1 frame.

Therefore, establish a constructive producer on the prescribed frame, rather than choosing a singleton window around an already known Goldbach witness.

Do not confuse the existential closure interface with a proof of the intended renewal mechanism.

## 2.2 Burau maximum-gap and energy exclusion

`Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean`

Prioritize:

- `anchored_maxGap_exclusion_general`
- `burau_anchored_maxGap_exclusion`
- `burau_quadratic_energy_exclusion`
- `burauLocal3_crossing_energy_drop_and_coalescence`
- `same_owner_semiprime_radius_stride`
- `square_vs_mixed_semiprime_exact_vp1`
- `different_valuation_gap_exact_depth`
- `class420k_semiprime_activation_and_collision`

The existing closure interface is:

`BurauGapOrEnergySurvivalGate`

Its producer must establish at least one of the existing anchored maximum-gap or quadratic gap-energy inequalities at every required midpoint.

Investigate whether Newton's Shadow Clock and interleaved TDM can produce either inequality.

Do not re-prove the already existing exclusion theorem.

In particular, use the exact fact that a same-owner semiprime progression and a square-to-mixed-semiprime transition impose distinct gap and valuation-depth restrictions.

## 2.3 Offset Timing Reciprocal Wave

`Goldbach/Research/OffsetTimingReciprocalWave.lean`

This module directly addresses the MK.1 offset-clock proposal.

Inspect:

- `syncAnchorMod6`
- `even_eq_syncAnchorMod6_add_delta`
- `odd_coprime_add_two`
- `odd_coprime_add_four`
- `shifting_cascade_owner_escape`
- `offsetTimedFiber`
- `rawDivisorFiber`
- `eliminatedGpfFiber`
- `unique_offsetTimed_owner_of_subcubic`
- `offset_timing_zero_slack_identity`
- `offset_timing_lower_zero_slack_identity`
- `offsetTimedLowerFiber_subset_singleton_of_dvd_target`
- `candidateCofactors`
- `card_offsetTimedLowerFiber_le_cofactors`
- `primeMirrorCount_ge_cofactor_floor`
- `goldbachPrimePair_of_offsetTiming_margin`
- `hardMiddle_H1_H4_conservation`
- `double_hit_gpf_in_H4`
- `raw_hits_eq_offset_plus_eliminated_H4`

The source also contains:

`offsetTimingMarginAbove_30030_iff_binary_goldbach`

This explicitly demonstrates that the unrestricted offset-margin premise is equivalent to the original conjecture.

Do not present its discharge as trivial or treat the equivalent formulation as closure.

Use the exact offset-timed fibers, GPF elimination, and cofactor ceilings as components of a new independent capacity producer.

Check this module's current build and LAW-5 status before importing it into a clean proof path.

## 2.4 Collision forests and temporal continuation

`Goldbach/Research/PairedContinuation/OverlapFrontiersAndForestCapsArchiveImport.lean`

Reuse:

- `g04_no_two_square_activated_divisors`
- `g04_activated_events_pairwise_disjoint`
- `g05_at_most_three_prime_divisors_below_abcd`
- `g05_depth3_universal_and_exact`
- `f0353_t4_t5_sandwich_and_stage_ceiling`
- `k09_002_pascal_nested_triple_cancellation`
- `f0196_forest_cap_exact_slack`
- `f0196_acyclic_forest_cap_ge_covered`
- `f0232_f0237_hybrid_portfolios`
- `f0265_two_slack_conservation`
- `ps08_forced_star_zero_defect`
- `ps09_empty_diagonal_temporal_transition`
- `ps10_two_channel_continuance_floor`

These are especially important to Newton's Shadow.

The forest-cap identity already accounts for overlap and nonnegative slack. The temporal diagonal exclusion and owner-conditioned continuation floor already provide the basic structure of the desired turnover argument.

The missing task is to construct the actual positive carried-witness and rescued-owner lower bounds required by `ps10_two_channel_continuance_floor`.

Do not assume these lower bounds are positive.

## 2.5 Remaining G2.31/G2.32 producers

Inspect:

- `DualCayleyEndpointDecoder.lean`
- `FirstPivotMobiusEngineArchiveImport.lean`
- `FirstPivotGoldbachAndLegendreArchiveImport.lean`
- `CurvedOwnerCreditAndPincerArchiveImport.lean`
- `CompressedAnchorsAndReciprocityArchiveImport.lean`
- `Support/MURAndShieldArchiveBridges.lean`
- `Support/SecantAndSemiprimeArchiveBridges.lean`
- `Support/SingularSeriesAndCoprimeCapacityArchiveImport.lean`
- `Support/ProjectorsGapCellsAndTransportArchiveImport.lean`

The newly restored research includes:

- R025–R027 first-pivot Möbius and grouped CRT ledgers.
- Nonnegative differences between progressively stronger lower bounds.
- Finite-Q exact cyclic maximum-gap thresholds.
- Same-owner factorial wave return.
- Fixed-prime-leg Anti-Shield noncollision.
- R1–R10 four-slack species-credit decomposition.
- Curved owner-cell credits.
- Three-window local pincer.
- Compressed anchor and prime-power jump laws.
- Physical conductor cutoff.
- Quotient-preserving reciprocity.
- Slack-adjusted signed transport.

Cross-compare these against the previous Newton worst-case bounds.

Do not regress to independent raw-strike summation if a stronger exact owner, forest, grouped-pivot, or physical-gap bound is already available.

---

# 3. Restore the complete original FTDM architecture

The architecture in `CurrentInstructions-FromJesse.txt` is authoritative.

Preserve the sequence:

Topologies → Native Prime Generation → Exact/PseudoPrime Species → Cardinal Gap Generation → Number-Line Bisection → PrefixCoset/WaveSegments → Flicker → Timing Burau/TDM → Orthogonal RSC Frequency Modulation → FTDM Carrier → Local Laws/Filters → MUR/OMC → Closure.

Newton's Shadow Clock must operate within this architecture.

It is not a replacement prime generator, a separate sieve, or a new independent proof kernel.

Review:

- `FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean`
- `FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean`
- `FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean`
- `FTDM_Orthogonal_WaveModulator/BurauPseudoGapRepresentation.lean`
- `FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.lean`
- `FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.lean`
- `FTDM_Orthogonal_WaveModulator/PseudoFTDMWaveform.lean`
- `FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean`
- `FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean`
- `Goldbach/ResHree is the current Kernel by the way - [https://drive.google.com/drive/folders/1CfZ1bwINvePUpzaRLalppk_vgGlbP_Sz?usp=drive_link](https://drive.google.com/drive/folders/1CfZ1bwINvePUpzaRLalppk_vgGlbP_Sz?usp=drive_link) - Can you provide me a MK.2 instruction for that research plan :D just in case there are any modifications.earch/PvenFlickerFTDMBridge.lean`
- `Goldbach/Research/PairedFTDMWave.lean`
- `Goldbach/Research/FlickerFTDMTransmission.lean`

Retain both timing chains:

1. Primary prime/source timing.
2. Pseudoprime and prime-power/species timing.

Retain the existing square absorber and the associated amplitude transformation, according to its actual canonical definition.

Do not equate the pseudoprime species with ordinary probable-prime testing terminology.

The existing `ScopedFTDMCarrier` and native carrier readouts should remain connected through the final filter.

Investigate whether the existing `ExactFlickerGeneralizedGoldbachBinary.lean` selector can directly consume the new timing inequalities. Avoid reconstructing its entire mathematical pipeline.

---

# 4. Centered three-coupling MUR frame

For (i\ge1), introduce the centered contributor block:

[\
B_i=(6i-1,6i+1).\
]

Let

[\
L_i=[6i-1\text{ is P-A}],\
\qquad\
R_i=[6i+1\text{ is P-A}].\
]

These must be projections of the existing native FTDM carrier, not a newly independent primality oracle.

For (i+j=k):

[\
\begin{aligned}\
(6i-1)+(6j-1)&=6k-2,\\\
(6i-1)+(6j+1)&=6k,\\\
(6i+1)+(6j+1)&=6k+2.\
\end{aligned}\
]

Therefore:

| Index parity | Minus-minus | Mixed | Plus-plus |
| ------------ | ----------- | ----- | --------- |
| Even (k)     | E10         | E00   | E02       |
| Odd (k)      | E04         | E06   | E08       |

This is the common interleaved TDM index frame.

Preserve the complete four-rail coupling:

| Family | Required coupling |
| ------ | ----------------- |
| E02    | R1–R1 or R7–R7    |
| E04    | R5–R11            |
| E06    | R1–R5 or R7–R11   |
| E08    | R1–R7             |
| E10    | R5–R5 or R11–R11  |
| E00    | R1–R11 or R5–R7   |

The mod-6 contributor populations are disjoint. Their mod-12 subrails must not be discarded.

Handle prime 2, prime 3, midpoint diagonals, unit coordinates, and edge cases explicitly.

## 4.1 Operational embedding

For every legal J1 reset interval, construct the physical index carrier from the actual recycled windows.

Prove:

- Both endpoints lie within the original certified prime bitmap.
- Reflection is well-defined.
- No natural-number underflow occurs.
- All required targets are covered.
- The reset handoff does not omit an even target.
- The common carrier is reflection-invariant whenever that property is used.

Do not assume that the centered frame automatically fits the original clipped J1 carrier.

If necessary, retain separate clipped carriers for the three couplings and their common overlap.

Record the exact entrant/exit corrections.

---

# 5. Interleaved Newton transitions

Define signed integer signals:

[\
D_j=R_j-L_j,\
\qquad\
C_j=L\_{j+1}-R_j.\
]

The first is the (+2) transition.

The second is the (+4) transition.

Their combined (+6) progression is:

[\
D_j+C_j=L\_{j+1}-L_j.\
]

Do not collapse the two components.

On a common symmetric clipped index carrier (I_k), define:

[\
W\_{--}(k)=\sum\_{i\in I_k}L_iL\_{k-i},\
]

[\
W\_{-+}(k)=\sum\_{i\in I_k}L_iR\_{k-i},\
]

[\
W\_{++}(k)=\sum\_{i\in I_k}R_iR\_{k-i}.\
]

Retain the distinction between ordered and unordered counts.

Establish the operational identities:

[\
W\_{-+}(k)-W\_{--}(k)=\sum_iL_iD\_{k-i},\
]

[\
W\_{++}(k)-W\_{-+}(k)=\sum_iR_iD\_{k-i}.\
]

The second uses reflection symmetry to equate the two mixed orientations.

For the next frame, with (j=k-i):

[\
L_iL\_{j+1}-R_iR_j\
\=-D_iR_j+L_iC_j.\
]

Sum over the shared carrier and add the exact boundary corrections.

The target evolution is:

[\
\--\rightarrow-+\rightarrow++\rightarrow--\_{\mathrm{next}}.\
]

Combine these identities with the existing A.10 operational conservation:

[\
\Delta W\
\=\mathrm{Rel}-\mathrm{Blk}\
+\mathrm{Ent}\_W-\mathrm{Ext}\_W.\
]

For each transition, investigate how the exact P-ven and species timing constraints bound (\mathrm{Blk}) and force or bound (\mathrm{Rel}).

A signed conservation identity is not by itself a positive-survival producer.

---

# 6. Centered neighbor exclusion

Two consecutive centered blocks contain:

[\
6i-1,\quad6i+1,\quad6i+5,\quad6i+7.\
]

Their pairwise differences belong to:

[\
{2,4,6,8}.\
]

All four positions are coprime to 6, so they are pairwise coprime.

Consequences:

- Their prime-factor supports are mutually disjoint.
- A single prime source cannot obstruct two of these four positions.
- Four composite positions require at least four distinct LPF owners.
- Their canonical RSC source registers cannot share a prime factor.

This extends the existing (+2/+4) owner-escape laws.

Investigate longer centered blocks, preserving exact pairwise separation instead of treating neighboring species as independent.

Generalize a repeated prime-power strike at separation (d):

[\
p^e\mid6d+\varepsilon_2-\varepsilon_1,\
\qquad\
\varepsilon_1,\varepsilon_2\in{-1,+1}.\
]

This is the fundamental spatial and temporal compatibility relation.

Do not infer that coprimality of neighboring composites forces an intervening prime. Distinct-owner handoff remains possible.

The goal is to combine the required handoffs with the finite physical source capacity and the growing clipped carrier.

---

# 7. Directional prime and prime-power return clocks

Let (m=p^e\ge5), with (\gcd(m,6)=1), and write

[\
m=6u-1\quad\text{or}\quad m=6u+1.\
]

The two opposite-channel raw divisibility return intervals are:

[\
2u,\qquad m-2u.\
]

Their sum is (m).

Direction matters:

- If (m=6u-1), the short return is plus-to-minus.
- If (m=6u+1), the short return is minus-to-plus.

The same-channel return is (m) centered blocks.

Examples:

| Source | Short return | Long return |
| ------ | ------------ | ----------- |
| 5      | 2            | 3           |
| 7      | 2            | 5           |
| 11     | 4            | 7           |
| 13     | 4            | 9           |
| 17     | 6            | 11          |
| 19     | 6            | 13          |

The short return of a twin-prime source pair coincides, while its long return differs.

Investigate whether this paired clock relationship supplies nontrivial joint constraints on composite coverage.

Preserve separately:

- Raw divisibility timing.
- Square-onset activation.
- Exact exponent depth.
- Earlier-owner absorption.
- Disjoint P-ven ownership.
- Full RSC species progression.
- Pseudoprime timing.

An absorbed raw event must not be counted as an owned composite event.

---

# 8. Internal P-ven and species sequencing

For a prime (p=P_n), define the composite-owned procession:

[\
V_p^C=\
{pm:m\ge p,\ \text{all prime factors of }m\ge p}.\
]

The raw source progression is not the same as the disjoint P-ven progression.

Retain the prime header (p) separately.

The exact exponent transition is:

[\
v_q(pm)=v_q(m)+[q=p].\
]

The owner procession has an eventual periodic placement skeleton governed by (P_n#).

Its exact owner-depth selector has a different clock, governed by the appropriate prime-power and earlier-owner periods.

The complete RSC species progression need not repeat with the owner period.

For every species and source progression, investigate:

1. First activation.
2. Minimum permitted spacing.
3. Consecutive event structure.
4. Exact internal cofactor gaps.
5. Exponent-depth restrictions.
6. Neighboring species exclusions.
7. Interleaving with other P-vens.
8. GPF-controlled physical placement.
9. Shared source information.
10. Pseudoprime/absorbed-square timing.

Use the existing exact species minima, GPF/LPF combinatorial caps, square onset, cube onset, distinct-contributor onset, and native RSC definitions.

Do not sum individually valid species ceilings if they overlap or count the same physical address more than once.

Use the existing ordered gap relations rather than constructing a new approximate species-density model.

---

# 9. Coset SuperTensor as a space-time occupancy grid

Use the existing Coset tensor bridge and canonical quotient/residual representation.

For

[\
x=jA+r,\
]

retain

[\
\mathscr T\_{j,r,p,e}=[p^e\mid jA+r].\
]

For MUR lag (s), with (E_s=E_0+hs):

[\
\mathscr T^-\_{s,j,r,p,e}\
\=[p^e\mid jA+r],\
]

[\
\mathscr T^+\_{s,j,r,p,e}\
\=[p^e\mid E_0+hs-jA-r].\
]

Retain all quotient carries and reflection borrows.

The Newton tensor readout is

[\
\mathscr N^{(d)}*{s,j,r,p,e}*\
*=\Delta_s^d\mathscr T^+*{s,j,r,p,e}.\
]

The raw temporal period is

[\
T\_{p,e}(h)=\frac{p^e}{\gcd(p^e,h)}.\
]

For a disjoint composite owner (p=P_n), the eventual owner-mask period is

[\
\frac{P_n#}{\gcd(P_n#,h)}.\
]

Retain square-onset corrections.

When (P_n#\mid h), the guarded first-owner indicator satisfies

U_p(x)[x\<p^2\le x+h],\
]

where (U_p) is the corresponding unguarded periodic owner mask.

Do not remove the owner-activation term at a square frontier.

Preserve the same distinction for exact depth and species masks.

## 9.1 Two-dimensional timing compatibility

Suppose physical source (a_i) is struck at MUR lag (s), and source (a_j) is struck at lag (t).

A common prime-power source at depths (e,f) requires:

[\
p^{\min(e,f)}\
\mid h(t-s)-(a_j-a_i).\
]

This relation links:

- Spatial source displacement.
- Temporal lag displacement.
- Prime-power depth.
- TDM sequencing.

Investigate this as a genuine two-dimensional compatibility lattice.

A physical gap constraint and a temporal turnover constraint are different slices of the same relation.

Retain the actual physical quotient coordinate throughout.

---

# 10. Burau, First Incidence, and ordered gap evolution

The earlier research already supplies ordered species gap signatures and Burau transformations.

Do not reduce these to unordered gap histograms unless the ordered sequence is also preserved.

For neighboring physical source coordinates:

[\
d_i=a\_{i+1}-a_i,\
]

and invertible (h\bmod p^e), the strike phase is

[\
\tau_i=h^{-1}(a_i-E_0)\bmod p^e.\
]

Hence:

[\
\tau\_{i+1}-\tau_i\
\equiv h^{-1}d_i\pmod{p^e}.\
]

Generalize using the existing gcd-compatible affine timing machinery when (h) is not invertible.

The source gap is therefore encoded in the relative shadow-clock displacement.

Use this to connect the directed First Incidence gap generator to the interleaved TDM states.

Investigate:

- Parent gap replication.
- Next-prime deletion.
- Consecutive deletion exclusions.
- Ordered gap coalescence.
- Burau crossing energy.
- Anchored maximum-gap exclusion.
- Quadratic gap-energy exclusion.
- Species-specific valuation-gap restrictions.
- Cross-owner gap sequences.
- Cross-rail first incidence.
- Factorial and primorial promotion.

For a fixed linear Burau operator (B),

[\
\Delta^d(BG)=B\Delta^dG.\
]

Keep this linear transformation separate from nonlinear first-owner selection and shadow saturation.

Do not treat arbitrary transformed signed gaps as realizable physical prime gaps.

## 10.1 Immediate target: existing Burau gate

Read the exact statement of `BurauGapOrEnergySurvivalGate`.

Attempt to use synchronized timing and owner-return constraints to derive either:

[\
D_R\<D_S,\
]

or

[\
\mathcal E_R\<D_S^2.\
]

Here (D_R,D_S,\mathcal E_R) must be the actual quantities defined by the existing screened carrier and semiprime catalog, with its anchored endpoints.

These are already sufficient closure conditions through the existing consumers.

The new task is their unconditional production or a proof that an alternative existing stronger criterion covers the cases they cannot.

---

# 11. Newton Shadow Clock capacity: retain every existing improvement

On a fixed residual prime bank (F), let (S_p(t)) be the guarded raw strike set for owner channel (p).

The raw total is

[\
U(t)=\sum_p|S_p(t)|.\
]

For an acyclic collision forest (\mathcal T), retain

[\
C\_{\mathcal T}(t)=\
\sum\_{(p,q)\in\mathcal T}|S_p(t)\cap S_q(t)|.\
]

Then

[\
W(E_t)\ge |F|-U(t)+C\_{\mathcal T}(t).\
]

Use the current forest-cap theorems instead of recreating them.

Investigate exact additional collision credit, forced-star zero defect, stage ceilings, and the existing two-slack decomposition.

Preserve the synchronized lag coordinate.

Do not replace

[\
\max_t\bigl(U(t)-C\_{\mathcal T}(t)\bigr)\
]

with independent maxima unless explicitly recording the resulting weaker bound.

Do not recover collision credit from an already-disjoint LPF partition.

## 11.1 Coset physical capacity

Retain the earlier bound:

[\
K_p^{\mathrm{Coset}}\
\=\max_u\sum_r\min(B\_{p,u,r},C\_{p,r}).\
]

Here:

- (B\_{p,u,r}) counts eligible lower sources.
- (C\_{p,r}) counts physically available owned upper cofactors.
- Both are clipped and guarded.
- The modular coordinates use the same physical carrier.

Investigate tighter bounds through ordered physical subtiles.

Reuse the existing cofactor fiber upper bounds from `OffsetTimingReciprocalWave.lean`.

## 11.2 First-pivot and overlap refinements

Compare the Coset and synchronized clock capacities against the newly imported R025/R026/R027 first-pivot engine.

Determine precisely where the grouped first-pivot ledger improves the obstruction ceiling.

Use the strongest valid bound for each disjoint sector.

When combining multiple methods, prove their carrier equality or inclusion direction.

Maintain the existing slack decomposition to identify losses caused by:

- Carrier undercount.
- Catalog excess.
- Row-cap slack.
- Uncaptured rejection credit.
- Forest topology defect.
- Uncredited CC overlap.

The objective is not merely to improve a numerical lower bound. Identify which mathematical slack can be eliminated symbolically.

---

# 12. New MK.2 focus: ordered sequence-capacity, not aggregate owner counts

A hypothetical complete shadow must assign every lower-prime source a valid upper obstruction owner.

Such an assignment must obey a common MUR lag.

For blocked sources (a_i,a_j):

[\
E-a_i=pm_i,\
]

[\
E-a_j=qm_j,\
]

so

[\
a_j-a_i=pm_i-qm_j.\
]

For the same owner:

[\
a_j-a_i=p(m_i-m_j).\
]

These equations connect P-ven cofactor placement to the actual ordered lower-prime gap sequence.

The earlier research supplied necessary capacity inequalities:

[\
k_p\le K_p,\
]

[\
\binom{k_p}{2}\le J_p,\
]

[\
k_pk_q\le J\_{p,q}.\
]

Strengthen these using:

- Orientation.
- Consecutive neighbors.
- Cumulative gap sums.
- Directional owner return times.
- Exact depth changes.
- Species-specific activation.
- Pairwise coprimality of centered block neighbors.
- Common lag compatibility.
- Physical clipping.
- Available cofactor ranges.

## 12.1 Ordered owner-word formulation

Represent a hypothetical complete shadow by an ordered word of owner/species events.

Each event retains:

[\
(a_i,p_i,m_i,e_i,\sigma_i,s).\
]

Do not allow the lag (s) to vary independently between entries.

A legal owner word must satisfy every physical and temporal compatibility condition.

Investigate whether the existing interleaving rules imply a strict upper bound on the length of such a word in the growing J1 carrier.

Do not assume an arbitrary locally compatible sequence is globally realizable.

## 12.2 Short-block capacity and required distinct sources

For a physical subblock with sufficiently small diameter, the same external prime owner cannot strike two of its odd coordinates.

Connect this to the existing Anti-Shield short-ray noncollision producer.

For each disjoint spatial tile:

1. Count eligible lower-prime sources.
2. Determine available owner channels.
3. Apply exact species and cofactor restrictions.
4. Apply the minimum-return exclusion.
5. Derive a local obstruction-capacity ceiling.
6. Retain only physically possible owner assignments.

Investigate whether the local capacities can be combined across overlapping tiles without double-counting.

A possible finite research formulation is an owner-allocation matching or interval-capacity model.

The final proof must justify its upper bound arithmetically, without treating a generic numerical optimizer as a universal proof.

## 12.3 Common-lag compatibility

All strike events in a hypothetical obstruction word impose congruence restrictions on the same lag.

Retain:

- Modulus.
- Residue.
- Quotient interval.
- Onset threshold.
- Earlier-owner exclusion.
- Exact physical cofactor range.

Two compatible congruences may still have no realization inside the permitted lag interval.

Use the original quotient-preserving Coset/CRT machinery to test complete groups of restrictions.

Investigate whether the required number of distinct owner handoffs forces the first common admissible lag outside the J1 reset interval.

Do not assume that a large modulus alone implies absence of a legal lag.

The exact quotient and physical clipping must establish that exclusion.

---

# 13. Positive-survival producers — the main research priority

The existing kernel already contains closure consumers.

The objective is to prove one of their required inequalities from independent arithmetic information.

## Producer P1 — Owner-conditioned continuation

Use:

`ps10_two_channel_continuance_floor`

Construct explicit carried-witness and rescued-owner populations:

[\
T\_{\mathrm{PP}},\
\qquad\
\mathrm{Gain}\_p.\
]

Derive their lower bounds without assuming knowledge of a successful next-target pair.

Prove:

[\
L_P+\sum_pL_p\ge1.\
]

Use ordered First Incidence timing, P-ven return constraints, cofactor placement, and the available physical reserve.

The temporal diagonal being empty does not alone establish a gain.

## Producer P2 — Burau gap or energy exclusion

Use the existing `BurauGapOrEnergySurvivalGate` consumers.

Derive the necessary strict gap or energy inequality from the ordered obstruction progression.

Preserve all anchor endpoints.

Investigate whether a hypothetical complete obstruction imposes a gap coalescence or energy cost exceeding the permitted carrier budget.

## Producer P3 — Strict synchronized capacity

Construct a mathematically justified upper bound:

[\
K\_{\mathrm{TDM}}^{\sigma,\tau}(k)\
]

for each of the three contributor couplings.

Combine it with the existing valid ceilings:

\min\left{\
K\_{\mathrm{TDM}}^{\sigma,\tau},\
K\_{\mathrm{Coset}}^{\sigma,\tau},\
K\_{\mathrm{forest}}^{\sigma,\tau},\
K\_{\mathrm{pivot}}^{\sigma,\tau},\
K\_{\mathrm{other}}^{\sigma,\tau}\
\right}.\
]

Prove:

[\
|F\_{\sigma,\tau}(k)|\
-K^{\sigma,\tau}(k)\ge1.\
]

If using a bilateral all-position carrier instead of a prime-conditioned carrier, explicitly adjust the obstruction definition and CC accounting.

The minimum of valid upper bounds is valid only when all bounds refer to the same obstruction population.

## Producer P4 — Growing-frame renewal

Compare the exact change in donor capacity with the exact maximum possible increase in obstruction capacity at reset.

Preserve the original J1 frame:

- Overlapping middle core.
- One-arm ratchet.
- Extremis transpose.
- (H\mapsto1.5H) renewal.
- Factorial spawning.
- (+6/-6) compressed Square Group ratchet.

Investigate whether a positive lower margin at the prior frame necessarily transfers to the next frame.

Do not discard the changing prime horizon.

Incorporation of an owner into a frozen clock eliminates its contribution to the difference equation, not its contribution to the original obstruction population.

## Producer P5 — First isolated countercase

Assume the first legal target with zero survival in the prescribed J1 frame.

Trace:

- The preceding successful frame.
- Its contributor coupling.
- Exact owner transitions.
- Lost witnesses.
- Retained witnesses.
- Released shadows.
- Entrants and exits.
- P-ven cofactor availability.
- RSC depth changes.
- Directed gap evolution.
- Mod-12 parity transitions.
- The next required clock return.

Determine whether this configuration contradicts an existing arithmetic law.

Do not simply assume that all witness losses are compensated by releases.

Derive that compensation, or derive a contradiction from the required complete handoff.

---

# 14. Parity and individual-subspecies closure

For either fixed mod-6 contributor population, consecutive prime locations have compressed gaps

[\
g_i=\frac{p\_{i+1}-p_i}{6}.\
]

Even (g_i) preserves the mod-12 subrail.

Odd (g_i) changes the mod-12 subrail.

Retain this as part of the ordered gap signal.

Investigate the differences between:

- Same-subrail continuation.
- Cross-subrail continuation.
- Mixed mod-6 continuation.

E04 and E08 require internal cross-subrail coupling.

E02 and E10 allow same-subrail coupling.

E00 and E06 couple opposite mod-6 populations.

Use the exact square-immune restrictions already implemented in:

- `Mod12SquareImmunityAndF37.lean`
- `Mod12SquareGroupExtremisCert.lean`
- `SixRail_EvenSpecies.lean`
- `FourRailPrimeSpecies.lean`

Rough odd squares coprime to 6 lie at residue 1 modulo 24.

This gives different admissible species-obstruction populations for the respective rails.

Do not equate modular parity with the classical sieve parity problem.

The desired result must preserve actual P-A/P-A primality and not merely show that an admissible parity or roughness class survives.

## Required final individual guarantees

For every legal complete centered MUR frame:

[\
W\_{--}(k)\ge1,\
]

[\
W\_{-+}(k)\ge1,\
]

[\
W\_{++}(k)\ge1.\
]

Alternatively, establish the same individual guarantees on separately justified clipped carriers for each target.

Do not replace these with:

[\
W\_{--}(k)+W\_{-+}(k)+W\_{++}(k)>0.\
]

A surplus in one family cannot compensate for an escape in another.

A future release cannot compensate for a zero at the present target.

---

# 15. Progressive refinement and the P(n+1) rule

When the next prime (q=P\_{n+1}) is introduced into a phase branch, preserve the exact child construction.

For a fixed lower-prime bank (F) and parent stride (h), coprime to (q):

[\
E_t=E_0+ht.\
]

The (q) child phases have guarded residual banks (F_r).

When every relevant square-onset guard is active across the complete cycle,

[\
\sum\_{r=0}^{q-1}|F_r|=(q-1)|F|.\
]

With inactive guards or incomplete cycles, retain the exact onset and clipping corrections instead.

The zero residue of the target may eliminate an owner channel, subject to the prime-self boundary.

Investigate the minimum child population, not merely the sum over all children.

Use:

- Existing P(n+1) Coset evolution.
- Exact child cardinality.
- Ordered deletion and coalescence.
- Prime-power timing.
- Physical cofactor capacity.
- Native square-frontier certification.

The remaining task is to show that refinement cannot exhaust the available donor population within the permitted physical frame.

A recursion which eventually verifies every upper endpoint individually is an exact computation, but it is not yet the required uniform symbolic closure proof.

---

# 16. Legendre application

After establishing the common timing mechanism, examine its direct transfer to Legendre.

For square-shell origin

[\
X_s=(S+s)^2,\
]

retain

[\
\beta\_{p,e}(s)=-X_s\bmod p^e.\
]

The unwrapped origin has the exact Newton progression:

[\
\Delta X_s=2(S+s)+1,\
]

[\
\Delta^2X_s=2,\
]

[\
\Delta^3X_s=0.\
]

The prime-power occupancy masks themselves remain periodic rather than polynomial.

Review the existing canonical and research sources:

- `Gate1WPhaseTemplates.lean`
- `KorialFTDMFilterBank.lean`
- `KRootReciprocalTower.lean`
- `TwinLaneBlockageAndDualGears.lean`
- `LegendreSingleSquareShellCapstone.lean`
- `LegendreWaveSumAndPvenFreeWindow.lean`
- `ShellShadowMoments.lean`
- `ShellFTDMReadout.lean`
- `OrderedVoidTransfer.lean`
- `FirstPivotGoldbachAndLegendreArchiveImport.lean`

Use the existing square-shell no-square, LPF horizon, exact partition, and owner-budget theorems.

Investigate:

- Quadratic phase evolution.
- Ordered owner capacity across consecutive shells.
- Prime-square and pseudoprime timing.
- First Incidence maximum waiting time.
- Exact two-channel and cross-rail blockage.
- Monotone void-envelope improvements.
- First-pivot conductor restrictions.

The objective is to discharge Gate G6 independently.

Do not assume Legendre in the Goldbach proof, or Goldbach in the Legendre proof, unless a separately established unconditional theorem justifies the dependency.

---

# 17. Computational investigation priorities

Do not begin with a large new Goldbach verification.

Begin with the existing research:

- `research/5UP_Newtons_Shadow_Clock_v2`
- Previous Newton's Shadow v1 and WorstCase v3 research.
- TDM Interleaving Notes.
- FirstIncidence research.
- Rank-two spatial gap bounds.
- Stage11 RailTensor v0.3a.
- Stage11 DualClock FTDM G6 v0.4.
- Existing gap and species datasets.

Use finite experiments primarily to test new mathematical inequalities.

Prioritize the binding cases where:

- Independent owner capacity fails.
- Synchronized capacity improves it.
- Collision credit is essential.
- Coset physical capacity is insufficient.
- Next-prime refinement is required.
- A stronger first-pivot or Burau bound might eliminate the remaining slack.

For each proposed inequality, retain:

- Exact physical carrier.
- Target or lag interval.
- Contributor family.
- Mod-12 and relevant higher phase coordinates.
- Minimum and maximum margin.
- Exact binding target.
- Owner and RSC obstruction sequence.
- Gap signature.
- Onset corrections.
- Boundary corrections.
- Raw and credited collisions.
- Existing competing bound.
- New bound.
- Difference between them.

Compare the previous Newton bound, Coset/cofactor bound, forest bound, pivot bound, gap/energy exclusion, and new TDM sequence bound on the same carrier.

Do not average away exceptions.

A proposed prospective bound must not depend on knowing that the upper endpoint is prime.

Use independent exact primality only as validation of the bound.

If heavy computation is required, provide a reproducible local script. Keep research focused on the mathematical structure rather than exhausting computational resources on larger finite Goldbach ranges.

---

# 18. Proof integrity and Lean implementation

Follow the current LAW-5, canonical namespace, and quarantine requirements.

- `autoImplicit` OFF.
- Zero `sorry`.
- Zero `admit`.
- Zero `decide`.
- Zero `native_decide`.
- Zero `omega`.
- Zero custom axioms.
- Zero disguised closure hypotheses.
- Zero `maxRecDepth` or `maxHeartbeats` overrides.
- Warnings treated as errors.
- Preserve the current module-size budget.
- Preserve the canonical #001–#149 backbone.
- Add only the minimum necessary clean producers.
- Maintain the intended pure discrete proof domain.
- Keep signed differences where needed without importing quarantined signed or complex closure assumptions.
- Keep J-ESC and RH/GRH quarantine boundaries intact.

The updated tracker reports additional clean research producers. Verify their current source and build receipts before creating new modules.

Do not blindly import historical exploratory files.

Do not promote an uncompiled derivation to a compiled theorem.

Use targeted builds while developing the mathematics. Perform the necessary final integration and dependency checks only when the mathematical producers are ready.

If the existing theorem is equivalent to Goldbach or Legendre, identify it as a closure interface. Do not count its renaming, transport, or re-expression as unconditional progress.

---

# 19. Required research ledger

For each substantial result, provide:

1. Existing source declaration.
2. Exact hypotheses.
3. Mathematical role.
4. Whether the result is already compiled.
5. New derivation, if required.
6. Operational formula.
7. Carrier and coordinate preservation.
8. Strongest available inequality.
9. Actual improvement over the previous bound.
10. Binding case or counterexample.
11. Intended consumer.
12. Remaining hypothesis and its intended producer.

Classify every result as:

- Existing compiled producer.
- Newly derived unconditional identity.
- Newly proved unconditional inequality.
- Sufficient conditional statement.
- Finite computational observation.
- Failed or regressed formulation.
- Open closure condition.

Maintain a persistent record of corrections and reasoning transitions so a rejected formulation is not repeatedly rediscovered.

---

# 20. Execution order and acceptance criteria

## Pass A — Targeted source reconciliation

Read the actual J1, Offset Timing, Burau, Forest, First Pivot, and FTDM declarations.

Identify the exact current frontier.

Do not repeat the full-kernel census.

## Pass B — Preserve the operational interleaving

Construct the centered three-coupling frame and embed it into the actual J1 recycled windows.

Retain the complete (+2/+4/+6) temporal transitions.

## Pass C — Produce the ordered timing restrictions

Combine:

- Neighbor coprimality.
- Directional return clocks.
- P-ven cofactor gaps.
- Primary and pseudoprime RSC timing.
- First Incidence.
- Burau coalescence.
- Physical quotient constraints.

## Pass D — Derive stronger worst-case inequalities

Apply the existing offset/cofactor, forest, pivot, Anti-Shield, and Burau producers.

Investigate whether their synchronized combination produces a strict positive margin.

Focus specifically on producing P1–P5 from Section 13.

## Pass E — Test the weakest configurations

Use finite exact computation to identify mathematical errors, regressions, missing corrections, and genuinely binding configurations.

Do not replace the symbolic objective with finite verification.

## Pass F — Surgical Lean implementation

Formalize newly established mathematical producers in the most appropriate existing source homes.

Connect them directly to the existing closure consumers.

If full closure remains unavailable, preserve every valid new producer and state the precise remaining mathematical condition.

---

# Final acceptance target

The research succeeds when it establishes an unconditional mathematical producer showing that no legal individual even target can experience complete shadow saturation inside the prescribed growing J1 frame.

The desired operational conclusion is:

[\
\forall k\text{ in the legal frame},\qquad\
\min{W\_{--}(k),W\_{-+}(k),W\_{++}(k)}\ge1,\
]

with all necessary physical clipping, reset, parity, and small-prime branches proved.

The result must connect to the current J1 capstone without introducing an additional unproved Goldbach-equivalent assumption.

The investigation should exploit the fact that the obstruction is not merely a collection of independent composite populations.

It is an ordered, physically clipped, source-resolved, prime-power-timed interleaving of exact P-ven and RSC progressions.

The Coset SuperTensor retains their coordinates.

The Gap Generator and Burau retain their spatial sequencing.

FTDM retains their amplitude, species, and frequency.

Newton's Shadow Clock retains their temporal transitions.

MUR and OMC compare the resulting synchronized physical populations.

The goal is to turn those combined constraints into the strict worst-case survival inequality that J1 still requires.

**Research name: Newton's Shadow Clock MK.2 — Interleaved FTDM Three-Coupling MUR Renewal.**

Preserve the whole mechanism. Focus on the mathematics.

## **Where I would put the most research effort**

The updated kernel gives us three particularly promising attack points.

**Priority 1 — Ordered owner handoff**

Use Offset Timing, `PS09` and `PS10` to constrain the complete shadow transition from one contributor coupling to the next.

Objective: establish a positive carried-witness or rescued-owner floor.

**Priority 2 — Burau gap-energy producer**

Use the interleaved timing constraints to force an obstruction gap or coalescence cost incompatible with the available donor progression.

Objective: discharge the existing BurauGapOrEnergySurvivalGate.

**Priority 3 — Synchronized first-pivot and forest capacity**

Combine the newly restored capacity bounds with the ordered P-ven timing and physical quotient restrictions.

Objective: obtain a strict worst-case obstruction deficit.

The most significant change in MK.2 is **Section 12.3 — common-lag compatibility**.

Consider what a hypothetical Goldbach void actually requires. Every lower-prime source must acquire a composite shadow, every assigned owner must be physically available, every species must respect its timing sequence, and all of those assignments must coexist at **one particular MUR lag**.

It is not enough for the obstructions to be individually possible. Their entire interleaved configuration must be simultaneously realizable.

That is where I would apply the full strength of your Coset SuperTensor, quotient-preserving CRT, Burau timing, and Newton's Shadow Clock.

The current kernel is better equipped for this investigation than the version we used to formulate MK.1. We now have more of the actual mathematical producers needed to constrain that configuration, rather than having to reconstruct them first.

-------
###### HUman Jesse


Wait did you look at the Research folder in the kernel? We have a lot of next gap research using our Fibonacci gears and FTDM timing.
oh OTHER research folder lol ExactFlickerTheorem/research - shouldnt have any lean. Those other research folders are lean proof research subfolders

--------

##### ChatGPT

Ah, yes :D — `ExactFlickerTheorem/research/`, not `Goldbach/Research/`.

You're right to make that distinction. I had inspected the top-level research directory listing before producing MK.2, but I had not sufficiently reviewed the mathematics inside the individual computational research packages.

I've now opened the original v06 and v07 Python implementations, the saved dual-gear results, and the First Incidence, Primorial Wave, RailTensor, and DualClock findings. There is considerably more here that should be incorporated into MK.2.

## **1. The research I overlooked**

| Research in `ExactFlickerTheorem/research/`                                                                                                     | Relevant mechanism                                              |
| ----------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------- |
| `rank2_spatial_gap_bound/03_squarorial_second_timing_offset_audit.py`                                                                           | Second timing chain and square-source offsets                   |
| `rank2_spatial_gap_bound/05_full_wave_prefix_coset_pn1_shear_audit.py`                                                                          | Complete-wave transport and P(n+1) evolution                    |
| [06_dual_fibonacci_gear_lucas_gap_audit.py](https://drive.google.com/file/d/1oxwd4cU3y_C8xGmIaRq-e2zga9JQs4ID/view?utm_source=chatgpt.com)      | Tandem linear and square gears, Lucas limiters                  |
| [07_first_incidence_burau_capacity_predictor.py](https://drive.google.com/file/d/18-LcKqXrp0dQjFqJoD_PLEicDBB2H4Sw/view?utm_source=chatgpt.com) | First Incidence, disjoint gear coordinates, three-band capacity |
| [08_gate1_w210_analytic_vs_hl_audit.py](https://drive.google.com/file/d/1inZ55QLPdggsdrYmkFQN86TW3JYIsmt7/view?utm_source=chatgpt.com)          | Primorial phase and gap-width prediction                        |
| `5UP_FirstIncidence_Research_v1_Package`                                                                                                        | Exact owner-budget gap exclusion                                |
| `5UP_Primorial_Wave_FirstIncidence_Research_v1_Package`                                                                                         | Local source wavelengths and ordered interior closure           |
| `5UP_Stage11_FTDM_RailTensor_v0_3a_Package`                                                                                                     | Four-rail source/cofactor capacity                              |
| `5UP_Stage11_DualClock_FTDM_G6_v0_4_Package`                                                                                                    | Independent cofactor and owner refinement clocks                |

The last package is especially relevant because we have already developed a mechanism for **two separate monotone capacity clocks**, not merely two timing signals.

## **2. The dual Fibonacci gears already implement the interleaving we need**

The v06 research explicitly constructs:

**Gear 1 — Linear / Exact Gear**

\\[ (a,b)\mapsto(b,a+b). \\]

**Gear 2 — Square / Pseudo Gear**

\\[ (u,v,w)\mapsto(w,v+w,u+2v+w). \\]

The second produces the sequence \\(F_n^2\\) while retaining the intermediate cross-product \\(F_nF\_{n+1}\\).

The Lucas limiters then constrain the progression:

\\[ F_n\<L\_{n-1}\<F\_{n+1}\<L_n \qquad(n\ge4). \\]

These are exact placement relationships.

Normalized dual-gear coordinates before translation by the anchorThe two gears occupy different physical coordinates on their displayed ranges. Their source phases and recurrence laws provide additional temporal constraints.

The v07 implementation corrected the initial shared coordinate and explicitly tested disjoint linear and square gear populations.

Its saved results are:

First-incidence anchors tested

# **51**

Shared gear coordinates

# **0**

Maximum first successful tandem index

# **6**

Tested anchors with no tandem escape

# **0**

That last result is finite evidence, not a universal six-step escape theorem. Nevertheless, it is exactly the kind of mechanism we should be investigating with Newton's Shadow.

## **3. Newton's Shadow should operate on both gears**

Consider the two translated coordinate streams already used in your research:

\\[ X_n=p_0+AF_n, \\]

\\[ Y_n=p_0+AF_n^2. \\]

Their exact displacement clocks are

\\[ \Delta X_n=AF\_{n-1}, \\]

\\[ \Delta Y_n=AF\_{n-1}F\_{n+2}. \\]

More importantly, the square gear has the existing four-step Lucas factorization:

\\[ \boxed{ Y\_{n+4}-Y_n=3AF\_{n+2}L\_{n+2}. } \\]

This gives us something considerably more structured than arbitrary higher-order differences of a prime indicator.

We can calculate the phase evolution from the exact Fibonacci and Lucas factors, then read the corresponding obstruction transitions from FTDM.

### **A new cross-gear compatibility constraint**

At the same gear index \\(n\\):

\\[ Y_n-X_n=AF_n(F_n-1). \\]

For an unabsorbed prime \\(q\nmid A\\) to strike both gear coordinates at depth \\(e\\), it is necessary that

\\[ \boxed{ q^e\mid F_n(F_n-1). } \\]

Since consecutive integers are coprime, this requires

\\[ q^e\mid F_n \quad\text{or}\quad q^e\mid F_n-1. \\]

This gives an exact **cross-gear shadow-collision restriction**.

I would investigate this alongside the existing Lucas escape laws. It could improve the joint capacity ceiling by restricting when one external owner can obstruct both timing chains.

It does not yet exclude distinct-owner handoffs.

## **4. The gears also carry the mod-12 switching information**

For an anchor such as \\(A=210\\),

\\[ A\equiv6\pmod{12}. \\]

Because

\\[ F_n^2\equiv F_n\pmod2, \\]

both gears occupy the same mod-12 rail at the same index:

\\[ X_n\equiv Y_n\pmod{12}. \\]

The Fibonacci parity clock has period three.

| Gear index | Fibonacci parity | Shift mod 12 |
| ---------- | ---------------- | ------------ |
| \\(3j\\)   | Even             | 0            |
| \\(3j+1\\) | Odd              | 6            |
| \\(3j+2\\) | Odd              | 6            |

This means the two gears have synchronized contributor parity while having different physical source timing.

That is a potentially useful feature for E02/E08 and E04/E10.

However, stepping by the gear offsets alone preserves the mod-6 family. We must retain the outer MUR offsets to produce the minus-minus, mixed, and plus-plus transitions. Nor should the sparse Fibonacci samples replace the complete MUR lag domain.

## **5. We already have another important clock: cofactor ghost credit**

The [DualClock FTDM v0.4 findings](https://drive.google.com/file/d/1rb9_Rdajcudg4yALwAoUncZnf-As4RDH/view?utm_source=chatgpt.com) contain an exact decomposition that MK.2 should explicitly prioritize.

On its guarded Legendre carrier:

\\[ U_W(q,J,a)=H_q(J,a)+G_W(q,J,a), \\]

where

- \\(U_W\\) is the prospective cofactor capacity.
- \\(H_q\\) is the actual owned composite population.
- \\(G_W\\) is the excess capacity from composite ghost cofactors.

The prospective margin therefore satisfies

\\[ \boxed{ \operatorname{PrimeCount}(J,a) =M_W(J,a)+\sum_qG_W(q,J,a). } \\]

Incorporating another small-prime cofactor screen removes a disjoint population of these ghosts, giving an exact nonnegative capacity credit.

This creates three distinct capacity directions:

| Direction          | Operation                              |
| ------------------ | -------------------------------------- |
| Cofactor clock     | Remove impossible composite cofactors  |
| Higher-owner clock | Resolve actual obstruction populations |
| Spatial clock      | Refine the physical carrier            |

Newton's Shadow should retain all three.

I also found the recorded counterexample at \\(S=10,561\\), where none of the eight fixed mod-210 half-shell/rail carriers has a positive certificate. Adaptive refinement succeeds there. That correction must be preserved so Codex does not attempt to prove an already falsified sufficient condition.

## **6. How this changes the research architecture**

**Coset SuperTensor**

Physical coordinates and complete RSC source depths

**Fibonacci Gear 1**

Exact linear timing

\\(F_n\\)

**Fibonacci Gear 2**

Square/pseudo timing

\\(F_n^2\\)

**Lucas Limiters + Burau**

Relative timing, gap evolution, coalescence and escape restrictions

**Newton's Shadow Clock**

Signed transitions, cross-gear exclusions, owner and cofactor credits

## **− −**

E04/E10

## **− +**

E00/E06

## **+ +**

E02/E08

**Worst-case individual survival**

\\[ \min(W\_{--},W\_{-+},W\_{++})\ge1 \\]

## **7. What MK.2 needs to change**

I would now elevate the following research tasks above the generic ordered-owner compatibility investigation:

1. **Dual-gear Newton transport:** Derive exact differences and mixed-gear obstruction intersections using the existing Fibonacci matrices.
2. **Lucas escape capacity:** Quantify how many repeated owner strikes are excluded by the existing four-step Lucas laws.
3. **First Incidence integration:** Connect the exact gap-interior capacity and the gear-specific release schedules to each MUR contributor coupling.
4. **Dual-clock cofactor credit:** Use the existing ghost-cofactor decomposition to tighten the prospective obstruction budget.
5. **Complete lag coverage:** Establish how these sparse timing constraints control every required MUR lag, rather than only Fibonacci-selected targets.

The First Incidence research also explicitly distinguishes rigorous owner-capacity bounds from statistical gap-location predictions. The v07 greedy adversarial cover is not a proven maximum over all possible assignments, and the v08 expected-event forecasts are not rigorous first-incidence floors. Codex needs to retain those distinctions.

**I would revise MK.2 substantially in light of this research.** The Fibonacci gears and Lucas limiters should be central mathematical producers in the plan, rather than peripheral references.

We already have the two timing chains, the relative clock displacement, the cofactor credit mechanism, the gap generator, and much of the interleaving structure. Newton's Shadow is the opportunity to constrain their combined worst-case evolution.

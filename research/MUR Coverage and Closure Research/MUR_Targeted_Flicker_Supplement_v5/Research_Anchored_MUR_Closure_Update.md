## 19. Anchored bisection, full-wave gaps and fractional MUR frames

**Research continuation · 25 November 2026.** Bisection here means certifying every required target through an anchor and proving a symbolic bound for the remaining tail. The certified prefix is retained. The new construction now has exact anchored counts, complete physical wave predicates, coordinate-preserving shear, and a tighter full-rank loss cap. Section 20 connects these results to the existing P(n+1) and Universal Coset promotion rules.

### Anchor ledger and the domain of the remaining problem

| Provider | Certified target range stated by the source | Evidence available here |
|---|---|---|
| `SquareTailCoverage.goldbach_through_4194304` | Every even E with 4 ≤ E ≤ 4,194,304 | Native source compiled in the prepared baseline; used by the independently replayed centered-cap chain |
| `MirroredMUR.goldbach_through_223093290` in `Stage23DonorWindow` | Every even E with 4 ≤ E ≤ 223,093,290 | Current provider retrieved and read; its full import closure has not been independently replayed here |

The first anchor corresponds to M ≤ 2,097,152; the second to M ≤ 111,546,645 when E=2M. [SquareTailCoverage source](https://drive.google.com/file/d/1LZtf540JynH7Dc2aWGPTw7zo3LkFmD83/view) and [Stage23DonorWindow source](https://drive.google.com/file/d/1Fg5O_c-ruYsz3PC4cnUGXPWv8TaVCkms/view?usp=drivesdk) are recorded separately in the evidence package. The larger source joins its earlier prefix through 223,092,868 to 211 even offsets at 23#=223,092,870. Its displayed seam certificates use Boolean `rfl` trees and explicit Lucas witnesses. That source inspection does not substitute for replaying its dependency closure.

The actual native `ResidualMidpoint` predicate is M≥4 with both M and 2M−3 composite; its consequences give M≥6. The earlier M≥129 restriction belongs to a narrower previously discussed bridge, not to the definition. Beyond an established anchor, the relevant residual domain additionally requires E above that anchor. Prime M and prime 2M−3 retain their direct witnesses.

Accordingly, the earlier M=271 and M=337 examples remain diagnostics of slack in a local relaxation inside the closed prefix. They do not challenge the anchored strategy, and both midpoints are prime. The new efficacy tests below use the actual residual predicate beyond each named anchor.

### Exact anchored coset count and symbolic remainder

For a fixed positive modulus D and canonical residue set R⊆[0,D), define C(a,n) as the number of selected physical addresses in [a,a+n). `AnchoredCosetBisection` proves:

```math
C(a,H+tD+r)=C(a,H)+t|R|+C(a+H,r).
```

The anchor H is arbitrary. The final tail begins at the original anchored phase a+H; it is not reset to zero. The quotient/remainder specialization is exact:

```math
C(a,n)=\left\lfloor\frac nD\right\rfloor|R|+C(a,n\bmod D),
\qquad
0\le C(a,n\bmod D)\le\min(n\bmod D,|R|).
```

For the integer discrepancy Δ(a,n)=D·C(a,n)−n·|R|, the module proves zero discrepancy on whole periods, equality with the final-tail discrepancy, and |Δ(a,n)|≤D·|R|. Thus the periodic contribution has an exact linear coefficient and a remainder bounded independently of the number of periods. This is a compiled ingredient for symbolic convergence/divergence analysis. The modulus and mask remain fixed in this statement; the constant can grow when the stage changes, and an interval shorter than D consists entirely of a tail.

These results are connected to the native objects. Full-rank `ownedPvenCofactors` are exact prior-primorial residue windows, whose whole-period coefficient is the corresponding totient. `cofactorCollisionSlots` are exact mod-12 windows. Their actual intersection is counted at the lcm of the two moduli, with the actual phase retained. The finite owner-sum law keeps each row's own modulus and anchor. No restriction to semiprimes or squarefree cofactors is introduced.

### Joint placement and certified reflected-composite credit

Let D(M) be the upper prime bank (M,2M−3], let S(M)=π(2M−3)−π(M), and let P(M) contain the prime owners p with p²≤M−1 and p∤2M. For each owner, O_p is the full owned cofactor window, and J_p is its actual intersection with the admissible collision phase set for p≥5; the low owner is retained intact. Let R_p be the subset of J_p whose reflected address 2M−pk is nonprime.

`JointPlacementCredit` proves that the actual aligned loss row L_p satisfies L_p+|R_p|=|J_p|, and therefore gives the exact native accounting identity:

```math
|W_{<}(M)|+\sum_{p\in P(M)}|J_p|
=S(M)+\sum_{p\in P(M)}|R_p|.
```

For any certified finite prime-source bank Q, form a physical union of proper reflected strikes:

```math
X_{p,Q}=\bigcup_{q\in Q}
\{k\in J_p:q^2\le 2M-pk\ \land\ q\mid 2M-pk\}.
```

The square onset excludes the prime-self exception. A cofactor address struck by several sources is credited once. Every such strike is in R_p. If b_p denotes the previous valid row cap, the new cap is:

```math
B_Q(M)=\sum_{p\in P(M)}
\min\bigl(b_p,\ |J_p|-|X_{p,Q}|\bigr),
\qquad
S(M)-B_Q(M)\le |W_{<}(M)|.
```

The source proves B_Q is no larger than the previous cap and can only decrease as Q grows. All natural-number subtractions are protected by subset/cardinality inequalities. The p=3 row retains its exact actual aligned count; this part of the cap has not become an independent symbolic prime-count estimate.

Reflected LPF ownership supplies an exact disjoint decomposition of all rejected placements. The nonresonant diagonal p=q is empty under the physical product bound. This does not license removing every inner credit source that divides E: a different reflected owner q can divide E and still supply a valid credit. For example, E=462, p=5, k=7 gives E−pk=427=7·61, so q=7 is a useful proper credit even though 7 divides E.

### Beyond-anchor efficacy tests

The reproducible diagnostic checks the first two native-residual midpoints beyond each anchor. These are finite deterministic computations, not Lean proofs or a new certified prefix. All full-rank ledgers, proper-credit bounds, row caps, and source monotonicity checks passed.

| Target E | Upper prime supply S | Actual strict winners | Previous cap B | Cap with credit sources through 97 |
|---:|---:|---:|---:|---:|
| 4,194,306 | 140,336 | 28,047 | 536,365 | 201,620 |
| 4,194,308 | 140,336 | 14,601 | 469,750 | 169,920 |
| 223,093,292 | 5,896,966 | 445,945 | 27,163,829 | 8,639,715 |
| 223,093,296 | 5,896,965 | 897,128 | 30,723,449 | 11,365,456 |

The fixed cutoffs 7, 19, 31 and 97 all improve the cap monotonically, but do not yet make it strict at these points. An adaptive sweep through the prime sources finds the following exact first crossings:

| Midpoint M | Last non-strict cutoff and cap | First strict cutoff and cap | S−B at first crossing |
|---:|---|---|---:|
| 2,097,153 | 659 → 140,572 | 661 → 140,269 | 67 |
| 2,097,154 | 641 → 140,359 | 643 → 140,208 | 128 |
| 111,546,646 | 5,471 → 5,897,758 | 5,477 → 5,896,927 | 39 |
| 111,546,648 | 5,441 → 5,897,774 | 5,443 → 5,896,090 | 875 |

Thus an adaptive bank makes this specific bound useful on all four tested residual inputs. The tests do not establish a universal growth law for the necessary cutoff. At the full reflected square horizon, the cap equals the exact actual loss sum; that is a complete enumeration check and cannot independently establish a symbolic all-target surplus. The larger anchor remains source-inspected evidence regardless of these computations. Exact results, source hashes, implementation and runner are preserved as `Verification/AnchoredJointCreditDiagnostic*` in the supplement.

### First full-wave blockage

`FullWaveGap` uses the existing native whole-wave carrier [qW,(q+1)W), including every physical address. Its prime bank is exactly the native raster's prime filter on that interval, including low prime seeds where present. It distinguishes a prime-free whole wave from a wave with no paired MUR winner at target E.

Inside the native lower frame, the module proves that wave winner count plus the complete reflected LPF loss sum equals the wave's prime supply. Paired blockage is equivalent to exact exhaustion by those losses. Primal blockage implies paired blockage, but the converse fails: at E=46, the wave [6,12) contains 7 and 11, while their complements 39 and 35 are composite. This distinction is formally proved.

For an open gap (P,Q), an entire width-W wave fits exactly when its two physical edges fit. The equivalent phase-sensitive criterion is:

```math
\exists q:\ [qW,(q+1)W)\subset(P,Q)
\iff
\left(\left\lfloor P/W\right\rfloor+2\right)W\le Q
\iff
2W-(P\bmod W)\le Q-P.
```

The earliest possible starting quotient is floor(P/W)+1=ceil((P+1)/W). A full wave requires Q−P>W; Q−P≥2W suffices without a phase assumption. The first ordinary gap reaching width ten is 113 to 127 in the native theorem, but it contains no aligned width-ten wave; [120,130) extends past the right endpoint. This comparison is also formally checked.

| Fixed width W | First ordinary gap reaching width W | First completely prime-free whole wave, search starting at q=1 |
|---:|---|---|
| 6 | 23 to 29 | [90,96), q=15 |
| 10 | 113 to 127 | [200,210), q=20 |
| 30 | 1,327 to 1,361 | [10,800,10,830), q=360 |

The last column is finite computation, with all earlier quotients checked. The general module uses the native factorial lighthouse corridor to prove that a primal blocked full wave exists beyond every prescribed starting quotient, hence a first such quotient exists for every fixed W>0. This existence proof supplies no useful small numerical first-event bound. Promoting W changes the grid and the first-event problem; the starting quotient and width must remain part of the state.

### Fractional frames, full coordinates and the unit anchor

`FractionalFrameShear` proves reconstruction from the complete native three-level address:

```math
n=\left\lfloor\frac nA\right\rfloor A
+\left\lfloor\frac{n\bmod A}{W}\right\rfloor W
+(n\bmod A)\bmod W.
```

The shear (E,a)↦(E+δ,a+δ) preserves the actual opposite address E−a and its entire FTDM sample. The moved endpoint is read at its new address. Quotient carries, coset coordinates, and reflected borrows are proved explicitly. At the native !0=0!=1 anchor, QR(n,1)=(n,0): the quotient preserves the entire address. This is a complete coordinate anchor, not a claim of period-one primality.

For literal denominator twelve, E=12t and δ=t give the frame comparison 12t→13t. The new target is even exactly when t is even. The displayed endpoints t, 2t and 11t describe window geometry; the prime search ranges over addresses within the windows. The shear is not automatically the next E+2 target, and a fractional displacement can cross a wave boundary.

For a common fixed prime donor bank D, let F₀ and F₁ be the donors whose reflected endpoints fail primality at E and E+δ. The module proves:

```math
|\mathrm{SuccessBoth}|+|F_0\cup F_1|=|D|,
\qquad
|F_0\cup F_1|=|F_0|+|F_1|-|F_0\cap F_1|.
```

A strict bound on this actual union yields native winners in both frames, under the simultaneous physical lower-half guards. This provides the exact overlap credit needed for the suggested two-frame comparison. Establishing that strict union bound, or constructing separate successful banks at the two targets, remains quantitative work.

## 20. Applying the existing P(n+1) and Universal Coset promotion rules

**The existing rules apply.** The earlier description of promotion as a missing step was too broad: promotion machinery already exists in the native source. The task is to connect the anchored physical banks and their quantitative bounds to the applicable statements, preserving every horizon and clipping hypothesis. Universal Coset here retains the moving affine clocks, bilateral roots, resonance, full coordinates, and turnover; a residue projection alone is insufficient to represent that state.

### Native promotion results and the hypotheses they discharge

| Existing native result | What it supplies | Conditions to retain in the MUR connection |
|---|---|---|
| `pnPlusOne_unique_struck_copy_iff` | Exact newly struck copy for each old unit slot | Native stage, canonical slot and copy index |
| `pnPlusOne_survivor_card_evolution` | One-sided promoted cardinality (q−1) times the old cardinality | New prime q does not divide the old wheel |
| `transported_flicker_roots_and_bilateral_pn1_continuance` | Bilateral promotion count, opposing root shear, exact clipped two-clock count | Positive anchor, gcd(A,q)=1, canonical prefix bank; retain the prescribed clip |
| `pnPlusOne_square_frontier_certifies_primes` | Promoted survivors below the next square are actual primes | Full source completeness, canonical promoted range, u≥2 and u<p_after² |
| `fullSlot_wave_clock_and_nextPrime_first_owner` | Exact physical source phase and LPF ownership of a next-prime hit | Full slot address, prior-source coverage, coprimality and prime-self boundary |
| `prime_at_square_stop` | Actual-address primality after earlier proper owners are cleared | n≥2, n<p_after², earlier-owner clearance; explicitly retains n=q |
| `final_copy_of_occupancy` | An actual FTDM winner at the prescribed copy | Both endpoints clear earlier proper owners, physical lower-half and square-stop bounds, sufficient distinct occupied phases |

These statements were read from [PnPlusOneFlickerEvolution](https://drive.google.com/file/d/11t6UloT-M2CN6q2XIiq2-ZEVeiJ923X5/view), [PrimorialProgressionPnPlusOneRules](https://drive.google.com/file/d/1sZO7LrtcB0MXw5mGHYoy3yODGCDV4WZE/view), and [CayleyPeanoPromotion](https://drive.google.com/file/d/1IA1Z-wrro0M3JU0hpInNZKbveptxPpPb/view). The dedicated applicability audit records selected declarations separately from the new supplement's theorem inventory.

The bilateral whole-promotion law is exactly:

```math
|C_{\mathrm{next}}|=|C|\bigl(q-\omega_q(E)\bigr),
\qquad
\omega_q(E)=\begin{cases}1,&q\mid E,\\2,&q\nmid E.\end{cases}
```

The same native theorem separately gives the clipped interval count as its length minus the relevant one or two shifted-clock counts. That clipped component is directly relevant to anchored bisection and fractional frames. The complete-promotion multiplier counts all copies; the prescribed-copy receiver requires enough distinct occupied phases in the actual bank at that copy. Its numerical threshold is greater than one phase when E is zero modulo q and greater than two otherwise. Calling its offset bank one canonical wave additionally requires proving the offsets lie in that wave's range.

### New connection: prime conditioning leaves only one failure phase

The new `NativePromotionMUR` adapter uses the existing `prime_at_square_stop` theorem directly. For a physical bank of prime donors g, suppose the reflected address E−g is at least two, lies in the native lower half, clears every earlier proper owner, and lies strictly below p_after². With q=p_next, the native winner condition becomes:

```math
E-g\in\mathrm{frameWinners}(A,E)
\iff E-g=q\ \lor\ q\nmid E-g.
```

Consequently, failed donors are exactly those with E−g≠q and g mod q=E mod q. The newly active source can erase only one occupied donor phase, since the other endpoint is already prime. The adapter proves the exact winner/failure balance, the single-phase failure bound, and that **two distinct occupied donor phases suffice** for a native winner. The seed E−g=q remains a success even within the possible failure phase. Two phases are a sufficient criterion, not a necessary one.

The upper-raster specialization defines its candidate bank by filtering `murUpperPrimeBank` only for native earlier-owner clearance of the complements. Under M−1<p_after², sufficient phase occupancy produces an actual strict winner a<M in `frameWinners A (2M)`. Complement primality is a conclusion. The remaining input is an occupancy bound for this actual candidate bank; the theorem does not assume complement primality or an already existing Goldbach pair.

### Existing obstruction transport and factorial tiling

The native [factorial/primorial lighthouse source](https://drive.google.com/file/d/1gmjsxsibYaYF_dnhQK1gqNK1UgG07Jtn/view) already supplies `waveExternalStrikeCount_prefix_diff_and_period_sum`. With W∣A, W≤A, q coprime to W and the stated positive-index guards, it expresses the external strike count as a difference of reciprocal coprime-prefix counts, gives its per-wave floor envelope, and proves that q consecutive waves have total strike mass (A/W)·φ(W). It also bounds the actual first-owner wave count by this count. Proper-composite credits still retain their square onset and seed treatment.

`wave_to_prefix_cycle_reconstruction_poly` reconstructs the new qW prefix from the q actual old-wave copies, preserving their polynomial physical offsets. This provides a native transport route for the complete waveform as well as its mass.

The newer inspected `FactorialCosetOMCRatchet` source supplies `stepOMC_self_contained_promotion` and exact PA recognition below (N!)². The full Wave-0 source alphabet consists of primes below N!, not merely the incorporated primes at most N. Preserving that distinction is necessary when using factorial promotion for complete factorization knowledge.

The inspected caller `Mod12SquareGroupExtremisCert.ladder_four_unconditional_invariants` proves, for N≥6, the next-factorial square-root containment, 72∣N!, 2·primorialUpTo(N)∣N!/12, and complete physical middle widths divisible by 4·primorialUpTo(N) for the c=6 and c=12 cases. This is a concrete application of the anchored counting law: for the incorporated-wheel masks on those widths, the partial-tile remainder is zero. Sources outside that incorporated wheel, phase overlap, and square-frontier promotion remain represented explicitly.

These newer factorial/caller files were inspected as source and have not been independently replayed here. Their full-source pointers, hashes and exact hypotheses are recorded in `CosetPromotionApplicability`. Their survival gates still require a PA/PA witness at each target in the specified domain. A theorem carrying that premise does not itself construct the required witness.

### Fixed-bank recurrence and the correct tail quantifier

The newer [MovingDonorWindow](https://drive.google.com/file/d/1fA3lm8iRe8gofQd8ltebiVDSPNiqrzsP/view?usp=drivesdk) contains a useful `promoted_two_distance_hit`: two actual old prime donors with head-clear companions in the promoted square band and different next-source residues force a winner at the prescribed target. This is a concrete source-level candidate for the fractional/common-bank connection. Its recurrence theorems also give arbitrarily large successful copies under their hypotheses.

`Stage23DonorWindow` proves arbitrarily large successful copies and arbitrarily large copies where all sixteen old donors are composite in every multiplier class. The blocked-bank statement concerns that fixed donor bank, not failure of Goldbach. It does not contradict the promotion rules. It shows why the tail proof must use the evolving physical bank and establish the required statement at every target, rather than substitute recurrence at selected large copies.

MovingDonorWindow and PrimorialWaveStage19 have now been retrieved. Replaying the larger Stage23 anchor still requires missing frontier dependencies including BitmapRemainder, PrimorialWaveBank and PeanoCofactorBand; the independent status is unchanged.

### Sequence toward symbolic closure

1. **Retain the certified prefix and state the exact tail domain.** Use the strongest anchor whose verification level is appropriate; keep the native residual predicate and separately closed immediate cases.
2. **Choose the physical factorial/primorial stage.** Record the full prefix, coset, wave quotient, local slot, target family, and !0 reconstruction. Use the existing promotion and reconstruction theorems.
3. **Exploit whole tiles before estimating tails.** Apply the anchored exact-period laws to the actual owned and phase-intersection rows. Where factorial divisibility removes the remainder, use that equality. Bound the remaining external-source and clipped-tail contributions explicitly.
4. **Transport proper credits with their square onsets.** Specialize the native clocks to the same joint physical carrier. For multiple reflected sources, use a union or disjoint LPF rows, retaining full exponent and composite-rank coverage.
5. **Prove the prescribed-copy occupancy or signed margin.** Connect actual donor supply and owner losses to the native P(n+1) receiver. A two-frame path must bound the common-bank failure union. A full-wave path must control paired loss exhaustion, in addition to primal supply.
6. **Prove stage-to-stage persistence beyond the anchor.** Establish a uniform sign for the chosen signed margin, or the sufficient distinct-phase occupancy at each required target, including newly activated owners, donor renewal, resets and seams. The existing promotion theorems are the transition mechanism; the quantitative premises must be discharged on their stated domains.
7. **Connect the resulting native winner to the Peano/FTDM closure receiver and audit the exact capstone.** The historical `full_MUR_success` body is still unavailable for direct repair. Its reported `sorryAx` dependency remains unresolved; the new standard-foundation audits do not retrospectively repair it.

The principal correction is therefore recorded explicitly: use the existing P(n+1) and Universal Coset promotion machinery as the transition layer, with the new anchored count and joint-credit results supplying its physical quantitative inputs. No uniform positive tail margin or unconditional all-target survival theorem has been claimed by this continuation.

### Formal verification inventory and deliverables

| New module | Public theorems | Principal contribution |
|---|---:|---|
| `AnchoredCosetBisection.lean` | 25 | Exact preserved-prefix extension, bounded remainder, native owner/collision windows |
| `FullWaveGap.lean` | 31 | Whole physical wave raster, gap alignment, first-event existence, paired loss coverage |
| `FractionalFrameShear.lean` | 28 | Full-coordinate carry/borrow, unit anchor, two-frame common-bank ledger |
| `JointPlacementCredit.lean` | 20 | Actual owner/phase intersection and monotone proper-strike union credit |
| `NativePromotionMUR.lean` | 6 | Existing square-stop rule connected to a prime-conditioned native MUR bank |
| Total this continuation | 110 | Added to the prior targeted 28 and raster continuation 100 |

Each new module has warning-as-error compilation, an axiom audit of every public theorem, and independent `leanchecker` replay. The audited foundations are only `propext`, `Classical.choice` and `Quot.sound`. The new-source scans have no placeholder/custom-axiom/forbidden-token or resource-override hits. The native sources remain unchanged. Native selected-provider audits are recorded separately and are not counted as new theorems. The combined targeted supplement now audits 238 public theorems across its three contribution groups; this is not a claim to have newly audited every declaration in the wider project.

The complete source, theorem inventories, hashes, logs, topological build order, research notes, source-only snapshots and finite diagnostics are in the [updated targeted proof supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal). The [verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal) separates formal results, finite computations, conditional receivers and unreplayed source evidence.

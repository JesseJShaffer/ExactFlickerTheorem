# 5UP v14 — Witness-clock pincers and collective return

## Status
New unconditional finite-carrier arithmetic lemmas, a cell-wide certificate construction and an audited finite comparison at 9!, 10!, 11!, 12!. No all-scale strict producer, no Lean compile, no Drive/kernel modifications. The finite construction uses source-clock lag masks; it is not a proof of a uniform positive floor for arbitrary factorial scales. Previous v13 selected-cell data reused for 9!–11! coordinates. Native wave generator is included unchanged from v13. Audit-only direct guarded divisibility uses the native prime alphabet, not a full upper bitmap.

## 1. Source review and required guards
Read mounted current-conversation copies of `BurauAnchoredSemiprimeExclusion.lean`, `SemiprimeWitnessPacking.lean`, `SemiprimeWitnessReturn.lean`, `PseudoFibonacciGearTransitions.lean`, `PseudoLucasLimiters.lean`, `BurauPseudoGapRepresentation.lean`, `EuclideanFractionSignatures.lean`, and v13 `return.py`/`cell_bounds.csv`.

- `burauScreenedRadii` includes odd lower endpoint, primitive `Nat.Coprime M r`, and no proper prime strike on either arm through sqrt(M). `burauScreened_lower_prime_and_upper_semiprime` and `burauScreened_sdiff_yields_goldbach` are the actual consumers. For odd prime a<M, r=M-a, primitive iff a does not divide E=2M. A prime donor does not need lower proper-strike screening. Do not drop the primitive guard in a connection to this consumer.
- `same_owner_semiprime_radius_stride`, `burauLocal3_crossing_energy_drop_and_coalescence`, `anchored_maxGap_exclusion_general`, `burau_quadratic_energy_exclusion` preserve gap restrictions; the latter requires a strict screened-carrier energy bound, not only a product-catalog energy value.
- `odd_factor_coordinates`, `square_coordinate_distance`, `square_coordinate_cap`, `window_packing` provide the existing square-coordinate producer. `f32_odd_prime_power_spacing_cap` and `adjacent_square_gap_lucas_floor` control diagonal powered events.
- `powerGearStep_factorization_and_square_step` supplies the powered Fibonacci step factorization. `ef25_factorial_tail_pincer` supplies exact rational intervals. Neither supplies a universal prime-gap bound or a prime donor clearance lower bound. Fibonacci teeth are not assumed to cover every prime clock.
- `factors_are_donors`, `return_product_budget`, `paired_return_budget`, `paired_floor_on_target` are the existing witness receivers. The v14 groups use distinct prime addresses; diagonal pairs a+a witness smaller evens explicitly, so no unproved existence of an original semiprime is required.

## 2. Coupled antitone displacement pincer (symbolic)
Let all canonical pairs p<=g consist of odd primes >=z and have products in [L,U], D=U-L<2z. For distinct pairs p<p', set alpha=p'-p>0, beta=g-g', kappa=beta-alpha. As in v13, beta>=alpha: otherwise either g'>=g or beta<alpha, and the product difference is >=2z. Same-source product spacing is at least 2z, so distinct products have disjoint factor supports. Define x=pg, x'=p'g', A=alpha*(g-p-alpha). Then exactly:

    x'-x = A - (p+alpha)*kappa
    kappa = (p+g)-(p'+g') >= 0, even.

Given p'=p+alpha, possible kappa satisfies

    max(0, ceil((A-(U-x))/(p+alpha))) <= kappa
      <= min(g-p-2alpha, floor((A-(L-x))/(p+alpha))).

The last upper restriction enforces p'<=g'. The interval before intersections has rational width D/(p+alpha)<2; hence contains at most one nonnegative EVEN integer kappa. This is a rational pincer for the center drop, with exact physical bounds. It is necessary, not sufficient for primality of g'=g-alpha-kappa. The pincer can be computed with signed Euclidean division; the existing factorial/Euler rational pincer is compatible, but exact division is already enough. For kappa=0, g-p>=2alpha implies x'-x=A>=alpha^2. Over any constant-center run the products increase; therefore sum of squared successive LPF gaps is <=D. If kappa>0, A >= 2(p+alpha) + (L-x) >= 2(p+alpha)-D. This couples source gap to center transition. These are local restrictions and do not bound the earlier-screened donor population by themselves. Retain both signed product displacements and the positive squared-gap energy; no assumed monotonicity of product x across different centers. Catalog max gap and anchored squared energy in cells.csv are descriptive, not a discharged Burau energy hypothesis.

## 3. Transposed lag-clock theorem (symbolic)
Take a target cell E_t=E0+h*t for 0<=t<J, even E0,h, M1=E_(J-1)/2, z=floor(sqrt(M1))+1. Fixed Q consists of distinct odd certified primes in [z,floor((E0-3)/z)] with 2 max(Q)<=E0/2, E0-max(Q)>M1, and all reflected endpoints >=3. Require z^3>max upper endpoint, and union clip [L,U]=[E0-max Q,E_(J-1)-min Q] has width <2z for the matching and pincer bounds. These are arithmetic guards verified in each cell. The fixed earlier source screen through z-1 is conservative for earlier t, but clearing it suffices for the actual Burau receiver. Let B_a be the union of:

1. Earlier source clocks: for each prime p<z, t satisfying h*t congruent a-E0 mod p. Since upper endpoint >M1, the proper strike is automatic and p^2<=M1. If p|h, the clock is all lags or empty. Else t_p=((a-E0)*h^{-1}) mod p; t=t_p+p*j with the quotient clip 0<=t<J.
2. Primitive guard clock: a|E_t (equivalent to gcd(M_t,a)>1 for odd prime a). Same linear congruence with modulus a.
3. Late canonical products x=pg, z<=p<=g primes, in [L,U]. Each event enters donor a's failure clock only when t=(x+a-E0)/h is an integer inside [0,J). Obtain candidate GPF from clipped quotient prefix [max(p,ceil(L/p)),floor(U/p)]. No upper primality labels are needed. If earlier screening passes, every remaining composite is such a semiprime because z^3>U. Squares are included. Conversely, every clock event fails the primitive screened PA-PA return. The union is exact for the stronger fixed-z screen.

For distinct donors a,b, same earlier-source simultaneous loss requires p|(b-a); on a common odd rail 12p divides their difference (p>=5). For distinct sources use the CRT with actual lag coordinates: t=r1+m1*j, m1*j congruent r2-r1 mod m2. Compatible iff gcd(m1,m2) divides r2-r1; solve for j modulo m2/gcd, obtain canonical t0 mod lcm. Exact intersection cardinality in [0,J) is 0 if t0>=J, otherwise 1+floor((J-1-t0)/lcm). Singletons from late events must equal t0 mod lcm and lie in the clip. Products of moduli greater than J do not automatically imply zero; retain the residual. This rule extends to any number of clocks by iteration. No naked CRT assumption. The code uses compact lag masks to represent these exact finite progressions.

For any group G of distinct donors, all fail simultaneously iff t lies in intersection_{a in G} B_a. If that intersection is empty, at least one member is a valid PA-PA donor for every lag in the cell. For pairwise disjoint groups G_j with empty failure intersections, W(E_t)>=number of groups simultaneously for every t. More generally if each donor appears in <=Delta groups, W>=ceil(number of groups/Delta). This is a direct cell-wide receiver, not a per-target survivor count. The exact group intersection can also be certified by clipped CRT progression intersection/union without bitmaps. Greedy grouping is not necessary for the theorem; it just chooses finite certificates.

A weaker separate-bound version uses early-only groups: at most K late products can obstruct distinct donors at any t, so W>=max(0,earlyGroups-K). Phase-conditioned groups are counted separately in each r mod h and subtract K_r. In v14, coupling early and late offsets before taking group intersection is considerably stronger. Do not combine groups from different target cells to inflate physical counts.

## 4. Finite checks
48 cells (12 per scale, all six mod12 families, two subframes, one representative phase per family), 726 lags total; not complete renewal rungs. 2124 common-catalog event-cell records, 6 squares and 2118 distinct semiprimes; 2076 adjacent displacement pincers. 2229 disjoint-group certificates, 11402 donor-group incidences (disjoint within each cell). All 48 positive. Native primes generated only to 2*isqrt(1.5H)+100; no full upper bitmap or full composite catalog, only the narrow rough catalog. Direct audit after certificates were frozen used exact prime divisor checks through sqrt(E), independently confirming each mask and floor. All assertions passed. Prospective-only run reproduces all certificate fields except audit columns, and the group and event files are byte-identical.

Minimum across 12 cells per scale:

| N | lags/cell | early-only groups minus full catalog | phase early-only groups minus catalog | joint disjoint-group floor | actual fixed-screen primitive PA-PA minimum |
|---|---|---:|---:|---:|---:|
|9|2|0|1|4|4|
|10|4|0|2|12|12|
|11|12–13|0|3|29|30|
|12|40–44|0|5|70|85|

Previous v13 minimum dense BS3 common-cell floor 4,11,25 for the same selected 9!–11! cells. Joint groups are a different finite certificate; do not imply a universal strengthening of BS3. No BS3 comparison at 12! in v13. Binding 12! first subframe phase146: E0=538876946, E1=538893326, 40 lags, 101 common products, 76 early-only groups, 70 joint groups, actual fixed-screen primitive minimum85. All lags share the same certified groups. The exact FTDM offset ledger records both RSC and pseudo square-absorber forms, Model A/B, graded/full squareorial and cubeorial signed offsets and source periods. For earlier clock events only source level and physical placement are retained; full individual early composite RSC decoding not performed. That is not a full FTDM waveform implementation.

Run: `python pincer.py`; prospective-only `python pincer.py --no-audit --out-dir prospective`. Requires numpy with bitwise_count; default uint64 limit J<=64. Larger cells need multiword or exact progression representation. No resource override or hidden trial factorization in prospective construction.

## 5. Kernel wiring, proposed not compiled
- `SemiprimeWitnessPacking.lean`: narrow_antitone_center_drop_pincer, constant_center_gap_energy_le_clip.
- `SemiprimeWitnessReturn.lean`: guarded_return_lag_clock_iff, clipped_clock_intersection_card, disjoint_return_groups_floor.
- `BurauAnchoredSemiprimeExclusion.lean`: common_fixed_screen_return_sdiff receiver, reusing actual primitive-screen and semiprime classification.
- Existing FTDM, pseudo-clock, and Euclidean fraction declarations remain unchanged; connect by physical address and retained quotient. Preserve no sorry/decide/native_decide/added axioms/omega in new proofs. No new closure assumptions disguised as lemmas.

## 6. Actual open symbolic obligation
Need an arithmetic producer of at least one nonempty group with empty simultaneous-failure intersection for every required cell, or a derived strict lower bound on the earlier screened donor bank versus narrow catalog, using actual prime/source structure. The pincer bounds the late catalog's placements, not the earlier-source loss. Clipped CRT intersection formula is exact but does not force it to vanish. A fixed finite donor bank can be obstructed by CRT on a large enough later target, so the growing factorial frame is essential. Neither finite success nor Fibonacci sampling nor shrinking coordinate error proves universal phase occupancy. The new method validates cells without target-wise upper primality, but still checks a finite lag mask; it is not scale-independent symbolic closure. Prioritize a uniform progression-intersection budget or donor expansion/renewal inequality before making further large sweeps.

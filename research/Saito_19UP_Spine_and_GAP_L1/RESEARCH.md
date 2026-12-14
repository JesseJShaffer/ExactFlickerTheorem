# 19UP, the base-12 spine, and a four-class target for GAP-L1

5UP research supplement · 5 December 2026

The principal target is a positive margin on every sufficiently large intersquare shell. At a fixed admissible cutoff, the project's signed prime-sum receiver reduces this to a comparison between four exact cofactor classes. The base-12 square-one phases refine the comparison on the physical greatest prime factor. They have an exact four-to-eight lifting law. Finite checks and a counting bound show why their complement also matters. The positive-frequency result below comes from the audited v3 block estimate and the fixed-bank receiver. The all-shell inequality is open. The new statements in this supplement are mathematical derivations and reproducible finite checks. No new Lean build or leanchecker replay is claimed.

## 1. The exact signed quantity on the 19UP carrier

Write L=N², U=N²+2N, T=N^β, 9/8≤β<8/7, with β fixed. Take all addresses m=jq in (L,U] with j≥2 and q>T prime. Each such q is the unique prime factor above N, since m<(N+1)². It is the actual GPF of m. For large N, q is coprime to any fixed wheel under discussion. For any d dividing that wheel, d divides j precisely when it divides m.

The canonical 19UP source lists 14 procession families. Its typed signature aligns observations on the same integer and its primorial ladder ends at 19#=9,699,690. The GPF dual chart returns (m,q,m/q). The square-root prime boundary chart, when it finds q, returns (q,m−q). Matching those two on m retains the same q while distinguishing the multiplicative cofactor from the additive complement. The mod-12 or mod-144 address is an auxiliary phase and does not serve as the squarefree weight period. [19UP source](https://drive.google.com/file/d/1N0hzapnsk0GwP19XXq4mISy448wPpk3f/view)

For g=1,2,3,6 put H_g=Σlog q and P_g=∏q over precisely these physical addresses with gcd(j,6)=g. An empty class has P_g=1. Addresses carry multiplicity in the product exactly as in the original sum. The interval primes themselves have j=1 and are excluded. Define

    B₆ = H₂ + 2H₃ − H₁ − 2H₆ = log(P₂ P₃² / (P₁ P₆²)).

To derive the target in this basis, set e=[2 divides j], t=[3 divides j]. The product c₆=(1−2e)(1−3t) has coefficient 1,−1,−2,2 in class order 1,2,3,6. It is the conductor-six Ramanujan sum, and the following calculation uses only integer arithmetic on its values. Use jumps u=1−2e and v=(u+c₆)/2. Their divisor coefficients at d=1,2,3,6 are (1,−2,0,0) and (1,−2,−3/2,3). Both are centered, have b₁=1 and have positive drift log 2 and (log 2)/2, respectively. At every physical address, 2v−u=c₆. Applying twice the fixed-bank receiver for v and subtracting it for u cancels the drift exactly. Thus

    θ(U)−θ(L) = B₆(N) + o(N).

This uses the fixed-weight asymptotic supplied in the mission and recorded in the project's paper derivation. The new uniform estimate would be B₆≥ηN for every sufficiently large N with some fixed η>0. For example P₂ P₃² ≥ 2ᴺ P₁ P₆² tests η=log 2 using a single comparison of positive integers. This particular η is a test choice. A smaller positive uniform η would also discharge the receiver. [LegendreLMT research folder](https://drive.google.com/drive/folders/1A0Q6xBjMp_5_jO1ZEF5py6PXe1j7so8i) · [Medium prime estimate](https://docs.google.com/document/d/1I2CHPncmiVWhlK_XbRSazqgfThDPvEXd/edit) · [Discrete cofactor-phase source](https://drive.google.com/file/d/1Mzzi0ukDK1QVCchLt05OmsxiE6_LqswI/view)

This calculation identifies one term that a dimensional reduction must preserve. Let T₀ be the total late mass and X₂, X₃, X₆ its parts with 2|j, 3|j, 6|j. Then B₆=−T₀+2X₂+3X₃−6X₆. Given just T₀, X₂ and X₃, the exact feasible range for the missing cell in an unrestricted nonnegative-mass model is max(0,X₂+X₃−T₀)≤X₆≤min(X₂,X₃). Even knowing both marginal totals leaves room for substantial variation. An upper bound on the joint mass X₆, coupled to lower bounds on the other signed terms on the same shell, is one concrete use for additional Exact Species, ownership and phase coordinates. The canonical 30-crest can also be recovered exactly from this basis and the extra test 5|j. Its jump is 1−e−t−[5|j](1−[6|j]).

## 2. What lifts on the base-12 spine

For primes p>3 the mod-12 unit rails are 1,5,7,11. The pair of signs χ₄(p), χ₋₃(p) distinguishes them. For integer powers of p, even exponents give 1 modulo 12 and odd exponents give p modulo 12. Going to deeper address moduli is a different operation. At depth k let R_k consist of r mod 12ᵏ with r²=1 mod 12ᵏ, the vanishing phases of the shifted polynomial r²−1. This refines the shifted kFlexp label. It does not replace the original character test χ₋D(r²−1)>−1. At k≥2 many primes are outside the square-one phases.

By CRT, 12ᵏ=4ᵏ3ᵏ. At the odd prime power the two solutions are ε₃=±1. For k≥2 the four solutions modulo 4ᵏ are ε₂+δ·4ᵏ/2, with ε₂=±1 and δ in {0,1}. Indeed one of r−1,r+1 has exactly one factor of 2, so the other must absorb at least 2k−1. At k=1 the only 2-part choices are ±1. There are four roots at depth one and eight at each deeper level. At every depth k≥2 the signs ((−1)^δ ε₂ε₃, ε₂, ε₃) identify these eight roots under multiplication with the eight coordinatewise sign triples. Adding 12ᵏ/2 toggles just the first sign. The kernel's sheet test X=YZ versus X=−YZ now gives an arithmetic label for δ. The sign of the physical positive factor triple (n,d,n/d) is separately (+++).

| Unit rail mod 12 | Square-one class mod 144 with children mod 1728 | Square-one class mod 144 with no children |
|---:|---:|---:|
| 1 | 1 | 73 |
| 5 | 17 | 89 |
| 7 | 127 | 55 |
| 11 | 143 | 71 |

The reduction from R_{k+1} to R_k lands only on δ=0 for k≥2. Each such parent has exactly two children, as either choice of the next δ gives the same parent and the two ε signs persist. A particular q on a continuing parent may still fail the deeper square-one test. For example the two children of 1 mod 144 are 1 and 865 mod 1728; 73 mod 144 has none. Every parent at depth one has two children. Finite checks enumerate all residue classes through depth five, verify multiplication, and compare the lifts to the formula. The CRT derivation covers every k. [Native mod-12 chiral bridge](https://drive.google.com/file/d/1Q2wm5cYpQzJomQLk86RzO5RCEcp6z2Iu/view) · [Native four-quadrant/eight-octant bridge](https://drive.google.com/file/d/1oy2q6Dlfanp8AqLZZSSfWSAOaOi1UCC5/view)

## 3. Physical tests and the deep-phase bound

For a phase cut on the cofactor j, every square-one phase has gcd(j,6)=1. A cut there would retain only the negative −H₁ term in B₆. The experiment attaches the phase to the actual GPF q, and crosses it with all four cofactor classes. At β=9/8 the strict cutoff is the exact integer inequality q⁸>N⁹. Factoring each physical shell needs only primes through its own square horizon. An independent cofactor-first enumeration recovers the same address sets on every shell from 2 through 256.

The table reports B₆/N and the contributions to that same quantity, retaining N as the denominator for every column. Rounded values are for readability. The receipt stores exact integer-product hashes, threshold decisions and a certified dyadic bracket for each contribution.

| N | q on continuing roots | q on terminating roots | All other q | Total B₆/N |
|---:|---:|---:|---:|---:|
| 394 | −0.356698 | 0.273017 | 1.530920 | 1.447239 |
| 1,000 | 0.207888 | 0.080041 | 1.212755 | 1.500685 |
| 1,026 | 0.147267 | 0.186724 | 1.691084 | 2.025075 |
| 4,000 | 0.133713 | 0.125475 | 1.541740 | 1.800927 |
| 14,400 | 0.163471 | 0.223583 | 1.823954 | 2.211009 |
| 48,925 | 0.182654 | 0.133951 | 1.626301 | 1.942906 |

All six anchors pass B₆≥N log 2. On the consecutive scan 2≤N≤256, eight fail that threshold, at 2, 8, 10, 22, 27, 34, 88 and 136. These are failures of the chosen numerical threshold at those indices. The exact finite B₆ differs from the shell prime mass by the fixed-bank remainder. The two are only asymptotically equal after division by N.

There is also a uniform obstruction to depending exclusively on deep square-one GPF phases. Put m=12ᵏ, J=⌊U/T⌋. The j-window for q has length at most 2N/j. At most 8(1+2N/(jm)) integers in that interval can belong to R_k. The absolute coefficient of a physical contribution to B₆ is at most 2. Hence

    |B₆ restricted to q mod m in R_k|
       ≤ 16 log U [J + (2N/m) Σ_{2≤j≤J} 1/j].

With β>1 fixed, J=O(N^(2−β)). If m/(log N)²→∞, the displayed upper bound is o(N), without an assumption about the distribution of primes. So the complement of those eight phases carries B₆ up to o(N). Keeping all phase classes as labels incurs no such loss. This bound concerns the growing-depth restriction on q and makes no sign claim about the eight phases at fixed depth.

## 4. A quantitative block consequence for the new test

Use the audited v3 bounds with c=10019/10000, x=X², e=501626770109/500000000000000 and L₀=c²−1−(c²+1)e. The sum of shell prime masses over X≤N<⌊cX⌋ is at least (L₀−o(1))X². Each shell has prime mass at most (8+o(1))N. With κ=7/10, write G for the number with shell prime mass at least κN. Summing the upper bounds separately on the two sets gives

    (L₀−o(1))X² ≤ κ(c²−1)X²/2 + (8−κ+o(1))cX G.

Thus the limiting inferior of G/((c−1)X) is at least 23101171718294570651/694817650000000000000, which exceeds 0.03324. Since κ>log 2, the receiver B₆=θ(U)−θ(L)+o(N) transfers every sufficiently large qualifying shell to the integer product test. The same is true after excluding q mod 12ᵏ in R_k if 12ᵏ/(log N)²→∞, by the preceding bound. Consequently **more than 3.3% of shells in every sufficiently large block of this ratio pass the integer test**, both on the full carrier and on the complement of the deep square-one classes. This does not determine the margin on the other shells, and the proof does not furnish an explicit onset. The v3 fixed-ratio mass bound is an input here. The rational calculation may be replayed independently in block_transfer.py.

## 5. What the lemniscate tests on the three-Geode branch

At a fixed n=du>0, the native squared radius is R⁴/(d²+u²), for R>0. A candidate p gives the same positive radius by the formula with (p,n/p) if and only if (p²−d²)(p²−u²)=0. The comparison therefore matches the unordered endpoints. Orientation, integrality and ownership remain attached to the physical record. In particular a reduced positive slope A/B occurs at n exactly when n=h²AB for an integer h≥1. Then (d,u)=(Bh,Ah). For a distinct semiprime n=ab with a<b, the rational coordinate (Y−X)/(Y+X) on the inverted point equals (b−a)/(b+a), determining the exact FLog offset log(b/a). For rank three, n/LPF(n) includes a middle factor. Retain the separate LPF and GPF incidences. [Native divisor spine](https://drive.google.com/file/d/1c8nRr9RRJ7yHR-C7MsDHxpccQMkITD90/view)

Two examples at D=7 have the same gap, 1,890, and the same ordered mod-144 endpoint residues (143,17), both continuing classes. All four endpoints are primes in [6!,7!), both products are 415 mod 1008 in (7²,7⁸], and both endpoint shifted characters are +1 at each product. Yet 1439·3329=4,790,431 has split/split endpoints and PrimeEX coefficient 4, whereas 1151·3041=3,500,191 has inert/inert endpoints and coefficient 0. Their exact arithmetic coordinates distinguish them. Their projected phase data do not.

On the existing matched candidate face of distinct rough semiprimes n=ab with a=LPF(n)<b=GPF(n), including the right-hand shifted gate, the left weight simplifies exactly to

    g(n) = (1+χ(a))(1+χ(b)) = 2 [χ(n)=+1] (1+χ(a)).

Thus on that candidate face let C be the sum of 1/n on χ(n)=+1 and let Tₐ be the same sum weighted by χ(a). Its matched PrimeEX mass is exactly 2(C+Tₐ). A uniform positive lower bound would feed the v3 distinct-prime harmonic projection. This is a second use of dimension removal and a separate research target from GAP-L1. The oriented LPF sign in this formula discriminates the displayed examples.

The native signed complex grid embeds two integer coordinates injectively. In the GAP calculation the conjugate Fourier terms combine into the integer function c₆. In the semiprime expansion a symmetric product observation leaves the oriented LPF term visible. These operations each preserve the information needed for their own observable. [Complex grid source](https://drive.google.com/file/d/1G53Pcs4v5E_DPuKDFDQZgOlU_bk_z6ro/view) · [Native Geode collapse](https://drive.google.com/file/d/1MEI118iC5Z0CnKg1pyiQPeoLK7naiL-8/view)

## Evidence and next proof obligation

| Item | Status |
|---|---|
| Native GPF reconstruction, mod-12 reflections, positive divisor spine and signed octant product law | Lean source inspected. Prior build reports are separate evidence. |
| Four-class receiver, all-depth phase lifts, deep-phase upper bound and block-frequency transfer | Paper derivations here. The block transfer uses the stated fixed-bank receiver and the v3 block bound. |
| Finite four-face and phase margins, rank-two split/inert counterexample, rational frequency constant | Executable evidence in this archive. |
| Eventual uniform B₆≥ηN at every N for some η>0 | Open. It requires an all-shell constraint on actual joint GPF and cofactor occupancy. |
| Positive three-Geode weighted mass uniform in the conductor | Open. The example shows why the oriented arithmetic information matters. |

A native Lean entry point is the finite product identity on the disjoint physical carrier, followed by the CRT root classification and its reduction map. For the analytic proof, a concrete next inequality is an owner- and species-resolved upper bound on 6X₆ against 2X₂+3X₃−T₀ on the same physical addresses. A bound only on full-period occupancy or the number of available octants does not give this weighted comparison.

Reproduce the three JSON receipts by running each corresponding Python file with no arguments and comparing its standard output with the checked-in JSON. Only the standard library is required. Inputs and constants from v3 are explicitly identified; no kernel or duplicate source archive is included.

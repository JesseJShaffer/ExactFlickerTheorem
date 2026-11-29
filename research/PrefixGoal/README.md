# Finite Jensen prefixes and all-degree row zero

**EFT source audit.** Direct square-cutoff pulses on the 420-wave and a separate address-by-address factorization reproduce the negative integer margin at 8,444. The next even input, 8,446, passes. The smooth comparison crosses zero inside the physical cell starting at 8,444. Its previously reported 8,429 boundary applied only to sampled strike sites. The full rail verifier uses a C++17 compiler and the project Python environment. [Results and replay commands](Prefix_proof_results.md#eft-source-audit-of-the-failing-prefix) · [Continuous crossing](Uniform_disk_proof.md#the-last-smooth-crossing-in-the-verified-prefix)

**One integer lower bound for all three families, 27 November 2026.** The weighted prime-power count on rails \(1,5,7,11\bmod12\) gives a single test at \(N=420m^4\). Its last failing positive even input in the independent calculation through \(2^{30}\) is 8,444. With the published zero-location theorem, the first three native theta moments give an explicit lower bound proving every even input from 8,446 onward passes. On the independent route, a Mellin argument proves arbitrarily long runs of successful anchors at unbounded heights. A bound on the spacing between successful multipliers by \(m^{o(1)}\) would suffice for all Jensen degrees and shifts. [Proof and integer inequality](Uniform_disk_proof.md#one-lower-bound-on-fourth-power-prefixes-for-all-three-families) · [Gap theorem](Uniform_disk_proof.md#gaps-between-successful-prefixes-and-unconditional-runs) · [Finite results and verification scope](Prefix_proof_results.md#a-single-lower-bound-for-the-three-jensen-families)

**Lower bounds from the physical derivative, 27 November 2026.** The wide-strip integral counts the full mass to within an explicit error tending to zero. Narrowing that strip loses exactly the positive integral over the discarded region. One nonreal quartet costs \(8\log2\) on a doubling window. Direct interval evaluation of the physical waveform clears the discarded region down to half-width \(1/4096\) through heights 31, 21 and 18 for ξ, χ₋₄ and χ₊₁₂. The earlier complete census gives respective absolute losses at most 0.080131, 0.122508 and 0.156696 on the windows ending at 212, 208 and 208. On growing windows the signed conductor rows give a lower bound whose ratio to the total tends to one in a shrinking strip. A separate classical density estimate gives a faster rate. Establishing the native additive bound below one quartet at unbounded heights remains the independent closure condition. [Analytic bounds and collar integral](Uniform_disk_proof.md#a-multiplicity-sensitive-lower-bound-from-the-physical-waveform) · [Numerical lower bounds, kernel checks and replay](Prefix_proof_results.md#direct-lower-bounds-from-the-transverse-theta-integral)

**Annular lower bounds, 27 November 2026.** A conjugate pair anywhere inside the inner square disk costs exactly \(4\log(H/T)\) on the height interval \([T,H]\). Lean verifies that physical credits leaving less than this amount on annuli with unbounded inner radii give every Jensen degree and shift. The reflected arithmetic bounds and parity give complete square-disk counts through inner parameters 212, 208 and 208 for ξ, χ₋₄ and χ₊₁₂. The resulting quantitative triangles reach degree plus shift 91, 139 and 178. A smooth estimate integrates the physical waveform against its translate and has an explicit all-height smoothing error. Shifts \(1/8\) and \(1/2\) cleared the threshold on both tested doubling windows in all three families. The independent source estimate for arbitrarily large inner radii remains open. [Results and replay](Prefix_proof_results.md#annular-lower-bounds-and-smooth-sign-correlations) · [Lower bounds and proof](Uniform_disk_proof.md#lower-credits-on-an-annulus-from-the-physical-theta-waveform)

**Current §5(1) result, 27 November 2026.** Lean 4.36 proves that the two published arithmetic zero-location statements imply every Jensen degree and shift for ξ, χ₋₄ and χ₊₁₂. The proof starts with the native theta kernels, constructs real-rooted approximating polynomials, and passes to every row. The published proofs of the two inputs were verified separately. The local theorem takes them as hypotheses. Coverage is **1.00** for the implication and **0.00** for a hypothesis-free §5(1) declaration in this checkout. [Lean theorem](PhysicalThetaJensen.lean) · [External verification](https://math.mit.edu/~drew/shortgrh/) · [Results and replay](Prefix_proof_results.md#all-degrees-from-the-completed-zero-theorems)

**Multiplicity and bisection.** In the physical frequency variable a parent disk of radius one suffices at every height. Lean proves that all degrees and shifts are equivalent to finding a center in every open interval where the two children lose at most one unit of analytic multiplicity. The actual theta packets conserved the parent count at 515 sampled centers. A separate enclosure covers every real center through heights 30, 21 and 18 for ξ, χ₋₄ and χ₊₁₂ respectively. A squared waveform retained its double zero at each family, and a positive offset exposed a lost conjugate pair. A paper estimate supplies a finite list of testable centers and sufficient source cutoffs in every dyadic cell. The independent proof still needs the count bound at unbounded heights and arbitrarily fine resolution. [Lean count theorem](FrequencyDiskBisection.lean) · [Tests and verification coverage](Prefix_proof_results.md#multiplicity-counts-in-physical-unit-disks) · [Contour selection and source schedule](Uniform_disk_proof.md#unit-frequency-disks-multiplicities-and-a-finite-arithmetic-test-in-every-cell)

**Independent physical criterion.** Let \(U(T)\) bound the logarithmic mass left after crediting verified real zeros inside the disk of radius \(T^2\). Lean proves that unbounded \(4\log T-U(T)\) along the physical samples suffices for every degree and shift. Applying the exact logarithmic threshold to the same 15 finite budgets extends the χ₋₄ inner height from 20 to 21 at \(T=24\) and from 186 to 187 at \(T=192\). Verification coverage for the unbounded physical estimate is **0.00**. [Proof and units](Uniform_disk_proof.md#logarithmic-savings-from-prescribed-physical-samples) · [Finite receipt](radial_saving.json)

The reflected eta calculation now bounds the join length needed for a whole Jensen row, including shifted rows. At degree 13, shift 7, all subsequent lengths from 8,106 for χ₋₄ and 21,122 for χ₊₁₂ pass using the physical moment margins alone. For a native proof at unbounded heights, the new radial sum turns a single off-line conjugate pair into a deficit of size \(4\log T+O(1)\). Its finite replay covers 15 family-height combinations. [Eta length theorem](Uniform_disk_proof.md#a-whole-row-cutoff-for-the-geometric-eta-joins) · [Physical zero-count criterion](Uniform_disk_proof.md#a-cofinal-logarithmic-budget-for-the-physical-theta-signs)

The same physical data at height 192 give a **single signed-margin certificate for every row** with \(d+n\le75\) for ξ, \(d+n\le117\) for χ₋₄, and \(d+n\le151\) for χ₊₁₂. This uses distinct real zeros for spacing and the Walsh sector for the other factors. The general eta construction gives one length of order \(D^4\log^2(D+2)\) for every row through \(d+n\le D\) when using the external completed-zero theorem. [Triangle certificate and growing length](Uniform_disk_proof.md#one-arithmetic-certificate-for-a-triangle-of-rows)

### Earlier finite and independent routes

This workbench tracks the Jensen route in §5(1) of the closure ledger. For **every** \(d\ge13\), the disk calculation now isolates four simple negative roots of the complete \(\xi\) row, six of the conductor-four row and seven of the conductor-twelve row. An exhausting sequence of certified disks along increasing degrees would suffice for every remaining row and shift. The verified disks currently have bounded radii. [Closure specification](../../Tracking/Closures.MD) · [All-degree disk proof, radii and verification](Uniform_disk_proof.md)

Pairing neighboring completion factors covers **every Jensen shift** on paper through degrees \(9{,}253{,}885{,}781{,}670{,}353{,}881{,}930{,}777\) for ξ with the published zero-free region, \(654{,}020{,}533{,}952{,}466\) for χ₋₄, and \(72{,}668{,}863{,}784{,}935\) for χ₊₁₂. An exact quartic allows two conjugate factors to restore one another even when each fails its individual sector test. The published zero counts provide partners above the verified height. The unrestricted supply or sign condition remains open. Lean verifies \(d+n\le13\) for all three families. [Whole-row and all-shift ceilings](Prefix_proof_results.md#complete-rows-from-neighboring-zeros-above-the-verified-height) · [Quartic proof and derivative-edge application](Uniform_disk_proof.md#pairing-neighboring-completion-factors-of-either-type) · [Physical theta donor examples](Prefix_proof_results.md#whole-jensen-rows-from-one-and-two-donor-assignments) · [Unconditional ξ theorem](XiDegree13.lean)

For **every degree and every shift**, the rescaled Jensen polynomial has only real roots inside the closed disks of radii 75,794,169,107,828,052, 63,949,567 and 8,387,584 respectively. The relative falling-weight comparison also applies on growing radii of order \(d/\log^4(2+d)\). For row zero, reality there depends on the completed zeros in the doubled disk. For sufficiently large shifts, the Bessel estimate gives an unconditional zero-free growing disk. [Shift ranges and disk proof](Prefix_proof_results.md#tier-a--the-same-disks-for-every-shift) The unrestricted all-degree claim still needs a signed estimate or a source of reality at unbounded heights. [Polynomial starting degrees and finite height applications](Uniform_disk_proof.md#tier-a--polynomial-starting-degrees-for-growing-jensen-disks)

The whole-row tail now begins by \((1/4+\epsilon)\sqrt d\log d\) at sufficiently large degree for every fixed \(\epsilon>0\). At shift \(n\), the closest zero of \(F^{(n)}\) has radius asymptotic to \(4n^2/\log^2 n\). At this transition at most \(o(n)\) conjugate source pairs can fail the sector test. A smooth positive comparison density passes every positive-shift row and can still fail row zero above any prescribed finite degree. [Phase proof and edge count](Prefix_proof_results.md#tier-a--whole-rows-from-concentration-of-the-bessel-phase) · [Comparison construction](Prefix_proof_results.md#tier-b--a-smooth-positive-kernel-preserving-every-positive-shift)

## Local Euler counts and the fixed dilation threshold

One Euler-product sample at \(2+i\tau\) now gives an independent positive count of nearby zeros. Prime powers through 128 suffice for an absolute arithmetic-tail error of \(1/64\) at every height. On all 603 finite charts, theta sign changes within 12 ordinate units of the center exhausted the target half-unit interval. This certified 79, 123 and 158 simple positive critical-line zeros through 200.5 for ξ, χ₋₄ and χ₊₁₂. The resulting all-shift Jensen degree ceilings from these physical data are 42,005, 41,635 and 41,444. A fixed hyperbolic-secant weight passed the stricter residual below one half on all 603 charts using sign brackets within two ordinate units. One uncompensated Euler sample requires a logarithmic collar. A positive combination of samples reduces the sufficient collar half-width to order \(\log\log T\) at stage height \(T\). Producing the necessary near-line zeros in every such collar remains open. [One-sample identity and growing test](Uniform_disk_proof.md#local-zero-counts-from-one-euler-sample-and-a-logarithmic-collar) · [Finite counts, budgets and replay](Prefix_proof_results.md#physical-dilation-tests-at-dyadic-centers)

The same families have an equivalent approximation test on bounded periodic waveforms. On the prescribed dyadic grid each center needs a witness capturing more than \(7-4\sqrt3\), about 7.18% of the squared kernel norm. A correction using a previously verified critical-line zero preserves every off-line obstruction. All 150 measured centers passed. An injected off-line zero forces a failure even at arbitrarily large height. [Threshold and physical corrections](Uniform_disk_proof.md#a-constant-threshold-on-physical-dilations-at-every-height) · [Verifier](dilation_distance.py) · [Receipt](dilation_distance.json)

## A prescribed grid for the all-degree test

The physical theta sampling sites can now be fixed before any signs are read. A circular weight at height \(T\) counts every missing interior zero with weight at least \(1/2\). The elementary smoothed total less the sampled lower count tends to the number of off-line zeros on a specified growing grid, including multiplicities and the possibility of infinitely many exceptions. Proving its lower limit strictly below two would close §5(1). The unconditional zero-density estimate gives a bound relative to \(T/\log^b T\) for every fixed \(b\); it still allows a positive integer deficit. On the fixed half-unit grid the independent arithmetic totals certified 28, 47 and 64 simple original zeros through ordinate 96 for ξ, χ₋₄ and χ₊₁₂ respectively. [Proof, schedule and harmonic correction](Uniform_disk_proof.md#a-prescribed-theta-grid-whose-deficit-counts-the-off-line-zeros) · [Finite tests and error budgets](Prefix_proof_results.md#prescribed-grid-tests-of-the-circular-count) · [Verifier](circular_zero_count.py)

The same physical brackets certify simple negative Jensen roots on a growing range of degrees. The ξ disk of squared radius 8,100 contains exactly 25 for every degree from 306,362. The corresponding character disks have 44 and 60 from degrees 922,560 and 2,037,756. At general height the local comparison preserves multiplicity. A frequency band containing only critical-line source zeros gives exactly real, simple Jensen roots at every degree above the calculated threshold, without a minimum spacing between the original zeros. [Local interval theorem](Uniform_disk_proof.md#exact-reality-in-individual-height-intervals) · [Three disk certificates and replay](Prefix_proof_results.md#prescribed-grid-tests-of-the-circular-count)

## Moving-height zero count from the two arithmetic descriptions

A positive-axis logarithmic derivative counts the weights of all zeros. A sign change of the reflected modular theta transform supplies a known real zero to subtract. An upper remainder below one certifies every zero in the target disk, including multiplicity. Replaying this test from the project’s own physical sources gives 24 simple zeros through ordinate 88.76 for ξ, 42 through 87.47 for χ₋₄, and 57 through 87.37 for χ₊₁₂. At derivative order asymptotic to the height, the four prime-power addresses 2, 3, 4 and 5 determine the positive-axis total with exponentially small absolute error. A second check uses the products of every two adjacent theta amplitudes and their squares. A differential perturbation handles multiple real zeros and gives an equivalent unbounded-height test. Proving its lower bound for the three arithmetic signals remains the all-degree step. [The count, cutoff law and conditional cofinal criterion](Uniform_disk_proof.md#a-positive-count-of-missing-zeros-from-an-euler-derivative-at-moving-height) · [Finite certificates, budgets and replay](Prefix_proof_results.md#zero-counts-from-a-positive-axis-derivative-and-reflected-theta-signs)

## All-degree test using physical prime sums

A monotone sum now gives one arithmetic target for each of ξ, χ₋₄ and χ₊₁₂. At each order the verifier weights physical primes in a growing primorial-aligned interval, compensates the square channel and subtracts an explicit clipping allowance. A uniform upper bound of **400** on the accumulated squared positive excess over **1** is equivalent to the all-degree Jensen contract. The square and higher prime-power error has a proved finite norm. Published zero heights give finite upper bounds on the monotone sum through coefficient orders around \(1.36\cdot10^{26}\), \(4.57\cdot10^{15}\) and \(3.61\cdot10^{14}\), respectively. The outstanding estimate concerns single primes on arbitrarily large intervals. [Definition and proof](Uniform_disk_proof.md#a-prime-only-test-on-growing-physical-intervals)

The receipt cross-checks the Euler and reflected theta calculations at \(s=2\), encloses the full first positive-order coefficient for all three families, and verifies positive coefficient matrices of sizes 16, 17 and 17. Coverage is **1.00** for the rational checks, **0.98** for the paper reduction with external analytic inputs and **0.00** for the unrestricted bound. Replay from this directory with `python3 -B prime_laguerre_blocks.py | cmp - prime_laguerre_blocks.json` in a shell with `pipefail` enabled. [Finite results and scope](Prefix_proof_results.md#a-one-sided-prime-sum-criterion-for-every-jensen-prefix) · [Receipt](prime_laguerre_blocks.json)

## Three arithmetic tests and their verification status

| Test | Result | Scope |
|---|---|---|
| Geometric even eta join | Each of \(K=1,2,3\) has a certified nonreal pair for both characters. Every \(K\ge650\) for \(\chi_{-4}\) and every \(K\ge1982\) for \(\chi_{+12}\) recovers six and seven simple negative zeros, respectively, on the certified outer disks. | The compact recovery holds at **every** \(d\ge13\) and for the transform. The radii are \(470-142(13/d)\) and \(290-68(13/d)\). [Exact update and zero certificates](Uniform_disk_proof.md#geometric-eta-joins--exact-update-strip-convergence-and-six-nonreal-zeros) · [Per-circle margins](eta_join_recovery.json) |
| Signed Laguerre lobes | Integer physical theta enclosures certify every one of the 630 critical signs at degrees 13–24. At \(d\ge2^{88}\), the largest successful disks have 6 simple negative roots inside 1,550 for ξ, 10 inside 920 for χ₋₄, and 11 inside 600 for χ₊₁₂. | The first omitted source has a uniform sign on a prescribed negative band under a computable source-onset bound. Extending the disk counts needs a margin for the retained packet. [Proof, square-cutoff addresses and budgets](Prefix_proof_results.md#signed-arithmetic-packets-at-critical-points-and-on-larger-circles) · [Receipts](signed_lobe_margins.json) |
| Simpson and Walsh | Nine historic ξ bands reproduce exactly. Refining \(6,8,9,10\) and adding \(13\) yields 14 strictly alternating signs. The minimum certified signed value exceeds \(3.098672180\cdot10^{-6}\). Ranked donors enlarge the finite row and give a conditional local theorem at the derivative edge. | The final Lean theorem proves the physical bands and applies the sign receiver. Its triangle takes only the degree condition \(d+n\le13\). The edge result needs real donor counts in explicitly sized intervals. [Unconditional ξ theorem](XiDegree13.lean) · [Local matching theorem](Prefix_proof_results.md#height-ordered-walsh-donors-and-a-local-matching-theorem-at-the-catalan-edge) |

A second growing-disk route now allows small imaginary parts in the finite approximants. For each family there is an explicit schedule of source cutoffs and Jensen degrees that confines every approximate zero to distance \(1/R\) of an actual completed zero on \(|z|\le2R\). Conversely, a proof that all the scheduled approximate zeros have \(|\Im z|\le1/R\) on a cofinal sequence of disks would give the all-degree claim, including when limiting real zeros are multiple. Whether the arithmetic signed packets obey that strip estimate at unbounded radius remains open. [Localization theorem and parameter budgets](Uniform_disk_proof.md#quantitative-near-reality-on-growing-disks-for-the-arithmetic-packets)

For each family there is now a single scalar condition. The harmonic average of \(\log|F|\) on the real line minus \(\log|F(1+i)|\) is a sum of positive weights over upper-half-plane zeros. It vanishes exactly when the whole zero set is real. Published inventories bound it above by \(2.4220\cdot10^{-25}\), \(2.1751\cdot10^{-15}\), and \(1.9576\cdot10^{-14}\) for ξ, χ₋₄, and χ₊₁₂, respectively. The remaining task here is to establish equality with zero. The interior value and the positive arm beyond \(t=1\) admit an absolutely convergent expansion over signed prime-power sources. [Scalar identity, inventory assumptions and error budget](Uniform_disk_proof.md#a-scalar-green-defect-for-the-arithmetic-reality-condition)

Coverage scores measure verification. The exact rational comparisons and the checked Lean implications score **1.00**, the external eta interval calculation scores **0.99**, and the analytic applications of the signed-packet and donor bounds score **0.98** and **0.97**, respectively. Unrestricted §5(1) scores **0.00**.

From this directory, the following commands reproduce the new numeric certificates. The margin verifier uses the signed packet generated by the first command. The eta join verifier with its chart flag repeats Bernstein, Schur and Sturm checks against that same packet. The comparisons below use a shell with pipeline status checking.

~~~sh
set -o pipefail
export PATH="$HOME/VirtualFiles/venv/bin:$PATH"
python3 -B signed_lobe_packet.py --check
python3 -B signed_lobe_margins.py --check
python3 -B negative_node_sources.py | cmp - negative_node_receipt.json
python3 -B eta_geometric_zeros.py
python3 -B eta_join_recovery.py --recheck-charts
python3 -B xi_degree13_simpson.py --check
python3 -B ranked_donors.py | cmp - ranked_donors.json
python3 -B collective_donors.py | cmp - collective_donors.json
python3 -B localization_budget.py | cmp - localization_budget.json
python3 -B green_defect.py | cmp - green_defect.json
~~~

The ξ proof also has an independent Lean 4.36.0 replay. Enter a Lake checkout with the pinned library objects and run the command below. On the verification host the compatible checkout was at the path shown. The checker builds the generated window dependencies inside a disposable workbench subdirectory, replays all 37 modules, and compares the compact manifest in a second interpreter. The three final theorems report only propext, Classical.choice and Quot.sound. [Public triangle theorem](XiDegree13.lean) · [Kernel manifest](xi_degree13_kernel.json) · [Physical proof and reproduction details](Prefix_proof_results.md#five-moment-simpson-certificate-for-the-classical-ξ-triangle)

~~~sh
cd /tmp/prefix-lean-1i4ym_js
lake env python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/PrefixGoal/xi_degree13_simpson.py --lean-check
~~~

## Which prefix the scaffold proves

The SmoothFlicker square-dilation rule extends to every power on the three actual Gaussian source sums. Retaining all single-owner cube channels places the first two-owner omissions at \(216,3375,42875\), respectively. A reflected smooth packet has a quantitative error on growing disks valid at every Jensen degree. Its first omitted signed source determines the sign of every moment correction. At conductor twelve the sign reverses when the full one-owner cube channel is included. The physical critical multiplier of each full kernel changes sign at most once, and its curvature supplies a strict variance lower bound for every degree-two Turán margin. The physical packets above establish those signs through degree 24. A lower margin uniform in unbounded degree is still needed. [Reciprocity and the single-crossing proof](Prefix_proof_results.md#smoothflicker-and-the-all-order-reciprocal-source) · [Growing-disk transfer](Uniform_disk_proof.md#reciprocal-power-packets-on-the-whole-spectral-strip) · [Rational receipt](smooth_flicker_receipt.json)

Replay from this directory with `python3 -B smooth_flicker_replay.py | cmp - smooth_flicker_receipt.json`.

Write \(f\in\{\xi,\chi_{-4},\chi_{+12}\}\), let \(\Phi_f\) be the project's time-zero Pólya kernel, and put

\[
 M_f(k)=\int_0^\infty u^{2k}\Phi_f(u)\,du,\qquad
 a_k=\frac{k!}{(2k)!},\qquad \gamma_k=a_kM_f(k),\qquad
 J^{d,n}(x)=\sum_{k=0}^d {d\choose k}\gamma_{n+k}x^k .
\]

Here hyperbolicity means every complex zero is real. For each fixed family and degree \(d\ge5\), the kernel supplies a tail starting at a cutoff \(N_f(d)\). The scaffold chooses the cutoff together with its proof. Equality belongs to the tail. That original choice proves finiteness. The subsequent Bessel estimate supplies an executable sufficient tail threshold for every degree. [Effective shift bound](Prefix_proof_results.md#tier-a--an-explicit-sufficient-shift-at-every-degree)

| Input | Consequence checked in Lean |
| --- | --- |
| Existing row-zero proofs through 12 | Every \(J^{d,n}\) with \(d\ge1\) and \(d+n\le12\) is hyperbolic. |
| One hyperbolic row-zero degree \(D\) with \(D+1\ge d+N_f(d)\) | Every shift in the prescribed finite prefix. See [DegreeDescent.lean](DegreeDescent.lean). |
| A row-zero node certificate for each integer \(\max(d,13)\le m<d+N_f(d)\) | Every shift \(0\le n<N_f(d)\) at the prescribed degree is hyperbolic. An empty certificate interval is allowed. The existing tail then gives all shifts. |
| Actual row-zero hyperbolicity for every \(m\ge13\) | Every degree \(d\ge1\) and every shift \(n\ge0\) are covered. |
| Signed core and tail bounds at ordered nodes for every \(m\ge13\) | The same all-degree conclusion, with the production of the bounds stated explicitly. |

Differentiation gives \((J^{d+1,n})'=(d+1)J^{d,n+1}\). Iterating carries row \((d+n,0)\) to \((d,n)\) with a positive scalar, including when zeros have multiplicity. Thus one row-zero proof can be reused across its whole diagonal. In particular the uniform row-zero input supplies every finite prefix without computing the GORZ cutoff. See `shifted_of_diagonal`, `Family.prefix_from_nodes`, `Family.from_prefix`, and `Family.global_from_high_rows`. [PrefixScaffold.lean](PrefixScaffold.lean)

For classical ξ, Griffin, Ono, Rolen, Thorner, Tripp and Wagner give an effective exponential-in-degree tail in Theorem 1.1. Their Corollary 1.3 already covers all shifts through degree \(9\cdot10^{24}\). The published coefficients are those in \(\xi(1/2+z)=\sum_k\gamma_k z^{2k}/k!\). The project's absorber equals ξ at \(s(1-s)\), and its Pólya expansion gives the same series at \(s=1/2+z\). The high finite degree range therefore has independent literature coverage for ξ. The Lean proofs here use the project kernel, including separate inputs for each character. [Article, Theorems 1.1–1.2 and Corollary 1.3](https://uva.theopenscholar.com/files/ken-ono/files/jensenadvmathaccepted.pdf) · [Absorber normalization](../../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) · [Moment expansion](../../RiemannHypothesis/Research/PolyaKernelAndXiMomentsBridge.lean)

## A placement inequality determined by the preceding coefficients

For a nonzero node define

\[
 C_{d,n}(x)=-\frac{\sum_{k<d}{d\choose k}\gamma_{n+k}x^k}{x^d}.
\]

The exact identity is \(J^{d,n}(x)=x^d(\gamma_{n+d}-C_{d,n}(x))\). Choose ordered negative nodes \(x_0<\cdots<x_d<0\). A sufficient interval for the **same** newest coefficient at every node is

\[
 \max_{j\text{ even}} C_{d,n}(x_j)<\gamma_{n+d}
 <\min_{j\text{ odd}} C_{d,n}(x_j).
\]

The sign changes force a distinct real root between each pair of successive nodes. Both the threshold identity and its implication for all degrees are Lean theorems. The rational certificate allows independent intervals for every preceding moment. Strict signs prove simplicity. For a limiting family with repeated roots, `row0_of_approximating_nodes` accepts coefficientwise convergence of certified rows of the same degree and a nonzero limiting leading coefficient. [PrefixScaffold.lean](PrefixScaffold.lean)

A way to choose the nodes *before* finding the newest moment is to use reciprocal polynomials. Write \(A_m(t)=t^m J^{m,0}(1/t)=B_m(t)+\gamma_m\). Then \(B_m(0)=0\) and \(A'_m=mA_{m-1}\). Suppose \(A_{m-1}\) has simple negative zeros \(t_1<\cdots<t_{m-1}\). The new polynomial has \(m\) simple negative zeros exactly when

\[
 (-1)^{m-i}\bigl(B_m(t_i)+\gamma_m\bigr)>0\quad(1\le i<m).
\]

Indeed the derivative has no other zeros, and the leading and constant coefficients give the two exterior signs at negative infinity and zero. Each critical location and each \(B_m(t_i)\) uses only earlier coefficients. The open inductive step is to put the *actual* new integral inside those thresholds at each degree. This critical-point proposal is a paper derivation. The original finite certificates used rational separators located from midpoint polynomials with all coefficients present. A second experiment now obtains every interior site using only earlier coefficients and verifies all twelve sign patterns. [Predictive site receipts](predicted_degree_nodes.json)

## Bisection of the actual signed kernel

`Family.eval_as_integral` identifies the polynomial value at every node \(x\) by integrating the following signed function of the physical coordinate \(u\)

\[
 F_{d,n,x}(u)=\Phi_f(u)\sum_{k=0}^d {d\choose k}\, a_{n+k}x^k u^{2(n+k)} .
\]

`Family.eval_split` proves \(J^{d,n}(x)=\int_{(0,T]}F+\int_{(T,\infty)}F\) for every \(T\ge0\), including the zero split. `Family.all_from_split_margins` accepts a different \(T_j\) and error allowance \(\varepsilon_j\) at every node of every degree. It asks for \(|\int_{(T_j,\infty)}F|\le\varepsilon_j\) and a signed integral on \((0,T_j]\) exceeding that allowance in the required direction. The theorem uses all \(m+1\) signs for the actual degree-\(m\) polynomial. A single lower margin independent of \(m\) is unnecessary. Establishing these inequalities for unbounded \(m\) remains the analytic problem. [PrefixScaffold.lean](PrefixScaffold.lean)

For designing the physical splits, put \(x=-r<0\). Since \(a_k=1/[4^k(1/2)_k]\), the polynomial multiplying \(u^{2n}\Phi_f(u)\) is

\[
 a_n\,\frac{d!}{(n+1/2)_d}\,L_d^{(n-1/2)}(ru^2/4).
\]

This follows coefficient by coefficient from the finite expansion of the associated Laguerre polynomial. If \(\rho_i\) are its positive zeros, \(2\sqrt{\rho_i/r}\) are candidate subdivision points for bounded interval integration. A proposed producer can sum lower bounds on favorable intervals, upper bounds on unfavorable ones, and a bound on the remaining tail. The finite-sum integral and the split theorem already accept the resulting estimates. This Laguerre proposal adds a way to locate sign changes in the integrand. Kernel positivity by itself is insufficient. For example masses \(9/10,1/10\) at \(u=1,4\) yield \(J^{2,0}=1+(5/2)x+(53/24)x^2\), with discriminant \(-31/12\).

### Where the FTDM carrier can enter

The signed theta source in the project retains the original integer \(b\), phase \(\theta\), character weight \(\chi(b)\), and square \(b^2\). For the odd character the theta moment also carries \(b\). A finite signed source sum can be grouped by a primorial frame using \(b=Wq+r\), retaining \((q,r,b)\), each primary and pseudoprime timing label, and its own signed weight. If an integer carries multiple labels, an ownership partition or an exact overlap correction is required when summing it. The tails from excluded source indices and from the integration boundary have different units before integration and need their own bounds. A square-root cutoff can certify compositeness at a bounded integer address. It does not truncate the convergent infinite theta series. The missing bridge for such a grouping is a signed lower bound after weighting and clipping at each Jensen node. No FTDM-to-Jensen sign estimate is assumed in the scaffold. [Signed theta and parity kernel](../../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) · [Native Omega V4 and Weil anchors](../../RiemannHypothesis/Research/NativeOmegaV4WeilAndAnchorBridge.lean)

The Goldbach analogy can be checked against the generalized formula itself. Its prime-species coefficient retains the monomials \(z^p\) for odd prime lower addresses \(3\le p\le E/2\) with prime complement. At \(z=1\) this counts wins. For example, at \(E=10\) the selected polynomial is \(z^3+z^5\), giving count 2 from \(3+7\) and \(5+5\). The Boolean is the test that this count is positive. The Lean wrapper builds both quotient/shear endpoint samples. Its selector theorem takes a proved prefix and a strict bound on the sum of reflected composite buckets. A second theorem takes `MidpointWaveActivationAbove 30030` as its input. Thus the constructive question on that route is which continuation produces activation on every residual midpoint. For Jensen the analogous question is which signed source estimates produce the margins for every degree. [IdeasConvoContinued, pp. 9–12](../../_a_NOTES/Conversations/IdeasConvoContinued.pdf) · [Generalized Goldbach theorem and producer signatures](../../Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean)

## Finite experiment and proof boundary

The stored experiment covers the twelve combinations of three families and degrees 13, 14, 15 and 16. It stores the normalized moment intervals, rational negative nodes, integer signed lower bounds, and exact top-coefficient thresholds. Lean checks all rational node tests by reduction and derives the corresponding hyperbolicity statements conditional on the raw integral enclosures. The unconditional project triangle through total degree 12 uses existing Lean proofs. [FiniteRows.lean](FiniteRows.lean) · [Exact finite certificates](finite_prefix_nodes.json)

| Family | Minimum old intervals requiring refinement at degrees 13 / 14 / 15 / 16 | Relative top-coefficient room at 13 / 16 with the new intervals |
| --- | --- | --- |
| ξ | 4 / 7 / 7 / 8 | \(2.56\cdot10^{-7}\) / \(1.08\cdot10^{-8}\) |
| \(\chi_{-4}\) | 1 / 5 / 6 / 7 | \(2.01\cdot10^{-6}\) / \(1.19\cdot10^{-7}\) |
| \(\chi_{+12}\) | 0 / 4 / 6 / 6 | \(5.28\cdot10^{-6}\) / \(3.74\cdot10^{-7}\) |

These minima are for the recorded nodes, using the new bands for orders above 12. At degree 13 the first working refinement subset for ξ is \(\{6,8,9,10\}\), and for \(\chi_{-4}\) it is \(\{8\}\). For \(\chi_{+12}\), using all thirteen old bands gives an open interval for raw \(M(13)\) with endpoints approximately 1413.261305640 and 1413.265624983. The audit checks the stated three-decimal closed band against the exact rational endpoints. The independent Lean proof now accesses the existing private enclosure directly and proves the new raw moment interval with Simpson quadrature. [Unconditional degree-13 proof](Chi12Degree13.lean) [Reuse audit and exact endpoints](reuse_audit.json) · [Existing character producer](../../RiemannHypothesis/Research/Chi12Row0Deg9To12JensenTheorem.lean)

### External enclosure and reproduction

The finite calculation uses directed interval arithmetic at 350 bits. It integrates on 256 panels of \([0,4]\) using 64 equally spaced nodes per panel and exact rational interpolation weights. The verifier checks exactness on monomials through degree 63. Root isolation proposes the sample nodes. Integer inequalities computed using the full interval endpoints verify every sign.

The numerical error budget is for \(0\le k\le16\). On the complex disks of radius \(1/8\) about panel centers, \(|u|<5\), and \(y=\pi b^2 e^{2u}/D\) satisfies \(\Re y\ge b^2/8\) and \(|y|\le2\Re y\) for \(D=1,4,12\). For ξ the factor \((4y^2-6y)e^{-y}\) is bounded using \((16t^2+12t)e^{-t/2}<64\) at \(t=\Re y\); the character terms carry at most a further factor \(b\). Summing the resulting Gaussian bounds gives a common kernel bound \(2^{30}\). The panel halfwidth/radius ratio is \(1/16\). Integrating the Cauchy remainder and bounding the quadrature remainder gives a total error at most

\[
 4\cdot2^{30}5^{2k}(1+\textstyle\sum |w_j|)\,16^{-64}(16/15).
\]

On the real panels the implementation caps sources at 80 and skips the rest when \(\pi b^2e^{2u}/12\ge512\). For the first omitted set, retaining Gaussian decay gives \(2^{30}e^{-80^2/32}\); for the latter, half of the exponential gives \(2^{30}e^{-256}\). Their sum is below \(2^{-240}\). The weighted panel budget multiplies this by \(4\cdot4^{2k}(1+\sum|w_j|)\). On \(u\ge4\), the same Gaussian estimates give \(|\Phi_f(u)|\le2^{20}e^{2u}\exp(-e^{2u}/8)\). Using \(e^{2u}/8\ge35u+180\) and \(u^{32}\le e^{32u}\) bounds the integrated remaining moment by \(2^{-200}\). The script applies the normalization and rounds outward to a dyadic grid of mesh \(2^{-260}\), then generates the project-scale raw integer bands. These are the paper estimates for the older 17-moment packet. The five-moment ξ Simpson proof above uses a separate, kernel-checked physical enclosure. Larger degrees require a fresh error budget. [Quadrature and sign code](moment_certificates.py)

From this directory with mpmath and SymPy installed, reproduce the receipts with

```sh
python -B moment_certificates.py --check
python -B reuse_audit.py --check
python -B predict_degree_nodes.py --check
python -B verify_height_and_panels.py
```

The Lean modules are opt-in. In an isolated copy of the pinned project with its normal Lake configuration, append the following library to the copy's `lakefile.toml`, then run the commands from the project root.

```toml
[[lean_lib]]
name = "PrefixGoal"
roots = [
  "research.PrefixGoal.PrefixScaffold", "research.PrefixGoal.FiniteRows",
  "research.PrefixGoal.Chi12Moment13Panels", "research.PrefixGoal.Chi12Degree13",
  "research.PrefixGoal.DegreeDescent", "research.PrefixGoal.Chi4ScalarPanels",
  "research.PrefixGoal.Chi4Degree13"
]
```

```sh
lake --old --no-cache --fail-fast --wfail build +research.PrefixGoal.Chi12Degree13:olean +research.PrefixGoal.DegreeDescent:olean +research.PrefixGoal.Chi4Degree13:olean
lake env leanchecker -v research.PrefixGoal.PrefixScaffold
lake env leanchecker -v research.PrefixGoal.FiniteRows
lake env leanchecker -v research.PrefixGoal.Chi12Moment13Panels
lake env leanchecker -v research.PrefixGoal.Chi12Degree13
lake env leanchecker -v research.PrefixGoal.DegreeDescent
lake env leanchecker -v research.PrefixGoal.Chi4ScalarPanels
lake env leanchecker -v research.PrefixGoal.Chi4Degree13
```

### Verification record, 2026-11-27

The original two modules built with warnings treated as errors in an isolated Lean 4.36.0 project using mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055`. Standalone kernel replay completed for both objects. All 24 public theorems reported axioms contained in `{propext, Classical.choice, Quot.sound}`. Both sources passed the project forbidden-token and line-count checks and use `autoImplicit false`. Both Python receipts reproduced, including the 12 sign certificates and all 39 comparisons with the old moment intervals. The conditional twelve-row table continues to use external raw bands. The new Simpson proof for the conductor-12 row uses its own kernel-certified bands. [Updated verification and proof scope](Prefix_proof_results.md)

## Guard regressions

| Guard | What the counterexample rules out | What the scaffold requires |
| --- | --- | --- |
| RH-GUARD-21a | A sequence with every Turán ratio at least 5/4 fails at degree 3. This witness tests that particular lower bound. | An inequality at every ordered node for the actual coefficients. |
| RH-GUARD-21b | Partial Taylor multipliers and a below-threshold Euler step can create nonreal zeros. | Equality with the true integral, or a controlled error at each node. |
| RH-GUARD-26a | The degree-13 probe with roots including \(-30\pm18i\) passes the tested Hankel orders through 7 and Grommer orders through 5, with positive strict \(L_1\). | A full degree-13 root count from fourteen signed nodes. |
| RH-GUARD-26b | The formal quartic \(((x+10)^2-1)((x+10)^2+4)\) has \(L_1\ge24\) and roots \(-10\pm2i\). | Strict signs of the polynomial itself. |
| RH-GUARD-26c | The negative-time ξ and character probes retain favorable low-order tests while failing at \(H_8\). | The original time-zero kernel, or coefficientwise convergence of hyperbolic approximants at the target. |
| RH-GUARD-26d | Two mixed-sign quadratics defeat the three tested composition operations. | Differentiation with a nonzero leading coefficient, an exact split, or the stated Hurwitz limit. |

The tracker identifies 26a and 26c as numerical probes and the other four as explicit Lean guard theorems. For ξ, proving every missing row would give RH via the project's Pólya bridge. For a character, the cited GRH bridge also takes its `CertifiedNoSiegelZero` package. The present finite calculations and conditional reductions leave those all-degree claims open. [Guard ledger](../../Tracking/Closures.MD) · [RH and character bridge](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean)

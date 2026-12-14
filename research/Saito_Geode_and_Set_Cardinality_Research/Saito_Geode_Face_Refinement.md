# Geode face tests for Exact Species, MUR and Flicker

**5UP · Saito · 5 December 2026**

The staged kernel contains the PrimeEX cubic Geode collapse, its Fuss–Catalan coefficients and its MUR radius-sum identity. This supplement uses the physical face labels before eliminating the position variable. It gives an all-shell reduction of the late prime count to **pairwise proper-owner intersections plus one repeated-triprime correction**, and bounds that correction uniformly below order \(N\). In a separate block calculation, enforcing shared residues across faces gives positive certificates at **\(c=1.0042\) direct** and **\(c=1.0092\) after the full Exact Species debit**. Uniform single-shell GAP-L1 and all-midpoint Goldbach remain open.

## What is already in the kernel

The source declaration `primeEx_geode_collapse_to_fuss_catalan_and_mur_integral` is in `RSCCubicGeodeCollapseAndPillar17BundleBridge.lean`. Under \(1-s\alpha^2\ne0\) it identifies the native rational equation with \(\alpha=1+(s+c)\alpha^3\). The declaration also supplies Fuss–Catalan/K-orial identities and the exact discrete mass \(6\sum_{r=0}^{M-1}(M^2-r^2)=M(M+1)(4M-1)\). Its SHA-256 agrees with the staged Run 36 manifest. Run 36 also reports a distinct four-dimensional numerical study with 4,300 evaluations and 186 brackets. The source review and archive evidence are recorded in `geode/native/native_source_receipt.json`. This handoff performed no fresh Lean build or axiom audit. [Native Geode bridge](https://drive.google.com/file/d/1MEI118iC5Z0CnKg1pyiQPeoLK7naiL-8/view) · [Run 36](https://drive.google.com/drive/folders/1-aEF-z0K8cANJ7nx1Lu7mM7Z1brbrITG)

On the bilateral rough carrier, `CubicSpecies.cubicSpecies_conservation` gives the exact relation between the PA/PA cardinality, the two composite debits and their physical intersection, assuming \(2\le z\) and \(2M<(z+1)^3\). The surviving one-leg species there are P_A, P_B (two distinct primes) and SQ_A (a prime square). The source’s capstone still calls for a strict margin. `AdditionalCatalan.exact_species_hadamard_prefix_wave_split` accepts a ring-valued weight on its stated prime and wheel inputs. This is an interface for carrying a face mask on the same physical prefix/survivor/strike partition. The native finite Catalan weight is \(\chi_4(n)/n^2\); its six formal PrimeEX markers and physical \(X^n\) are visible in `markedCatalanPowerSeriesTrunc`. [CubicSpecies](https://drive.google.com/file/d/1hZvBB_nbjNiIR7O8TTxQQE68kyCZmluZ/view) · [CatalanWeightingFunctions](https://drive.google.com/file/d/1Gy1Y5zFfNtuDl7dnaPfZTYpO6dJQ-hx8/view) · [AdditionalCatalan](https://drive.google.com/file/d/1_EH6Kdrr12-wcO_Ume6pFbSDqt2hYFvy/view)

## Eliminating a physical position while retaining its incidence

For two marked endpoint polynomials the coefficient at \(X^E\) is \(\sum_{a+b=E}f(a)g(b)\). With \(E=2M\), \(a=M-r,\ b=M+r\), this is a sum on one common radius. Apply the species predicates, proper-square cutoffs, cofactor range and original congruence phase before summing over \(r\). Otherwise \(A(1)B(1)\) includes cross-terms at unrelated positions. Cardinality, MUR mass, and signed Catalan mass are separate linear functionals on the resulting faces. The signed paired functional retains \(\chi_4(a)\chi_4(b)/(a^2b^2)\) at the original physical endpoints.

Wildberger and Rubine prove the formal equations \(S=1+\sum_{k\ge2}t_kS^k\), \(S-1=(\sum_{k\ge2}t_k)G\). A marker can itself be a function of a physical address, with multiplication taken pointwise. Keeping a formal degree variable makes substitutions valid without an analytic-convergence assumption. In particular one can specialize the proven factorization without numerically dividing by the sum of markers, which may vanish. [Wildberger and Rubine, Theorems 6 and 12](https://compasstech.com.au/gxwcatalan/hcgeode.pdf)

The native collapsed cubic specializes the **ternary** series to \(t=s+c\). Write the ternary coefficients as \(F_3(n)=\binom{3n}{n}/(2n+1)\). Then \(S(t)=\sum_n F_3(n)t^n\) and \(G(t)=S(t)^3=\sum_nF_3(n+1)t^n\). At each radius put \(t=uA(r)+vB(r)\), where \(A,B\) are the two endpoint masks. The mixed coefficients are
\[
 [uv]S=6 A(r)B(r),\qquad [uv]G=24 A(r)B(r).
\]
For a third subface \(C(r)\), the corresponding cubic coefficient of \(G\) after adding \(wC(r)\) is \(330A(r)B(r)C(r)\). A disjoint subdivision of a species face can therefore be summed back with exactly specified multiplicity. The paper’s uncollapsed equation \(S=1+uS^2+vS^3\) instead gives \([uv]S=5,\ [uv]G=16\). A verifier solved both equations coefficientwise through degree eight and checked the native normalization. These tree coefficients count decorations; an occupied arithmetic address still counts once.

### Reading a face from its cubic sums

For any physical MUR face \(F\) of a fixed target \(E>0\), define \(C_L=\sum_F a^3,\ C_U=\sum_F b^3,\ H_F=\sum_F ab=\sum_F(M^2-r^2)\). Then
\[
                 E^3|F|=C_L+C_U+3E H_F.
\]
This follows term by term from \(a+b=E\). It also holds with a common weight on all four sums. A degree-two MUR face mass and the two endpoint cubic sums thus recover the cardinality exactly when obtained on the same face. Alone, the whole-frame cubic total does not identify a prescribed mask. Native source examples already give distinct placements with equal low moments.

At \(E=2246,\ M=1123,\ z=13\), the jointly rough carrier has 55 radii. The actual row/column count matrix is:

| Lower / upper | P_A | P_B | SQ_A |
|---|---:|---:|---:|
| P_A | **31** | 11 | 3 |
| P_B | 8 | 0 | 0 |
| SQ_A | 0 | 2 | 0 |

On the PA/PA face, \(H_F=25{,}524{,}655\), \(C_L=11{,}782{,}353{,}613\), and \(C_U=167{,}461{,}992{,}013\). Substitution gives \(31E^3\) exactly. The marked ternary Geode coefficient is \(744=24\cdot31\). Subdivision by radius modulo four gives 17 and 14 occupied radii in the two nonempty pieces. The production method integrates powers through degree three on clipped CRT progressions by arithmetic formulas. An independent small-address oracle checks the counts and individual sums. These 31 pairs lie on the specified filtered carrier.

Applying the native bilateral cutoff \(z=\lfloor(2M)^{1/3}\rfloor\) to the original twelve V13 obstruction rows isolates **510** of their 4,760 positions. Of the 510, **507** are P_B/P_B, **2** are SQ_A/P_B, and **1** is P_B/SQ_A. Their total MUR moment is **3,616,336,068,549,286,918**. Both endpoint mod-4 classes are retained, including in the signed reciprocal estimates. An independent SQ_A/SQ_A case is \(49+121=170\), with MUR product \(5,929\). These are subdivisions of existing positions. Details and per-row receipts are in `geode/native/` and `geode/faces/`.

## The single-shell reduction

For one integer quotient window \([A,B]\), let \(z=\lfloor B^{1/4}\rfloor\). On its properly head-cleared positions, let \(h(q)\) count distinct primes \(p>z\) with \(p\mid q,\ p^2\le q\). Put \(M_i=\sum_q\binom{h(q)}i\). Thus \(M_0\) is the head-clear count, \(M_1\) counts single proper strikes and \(M_2\) counts pairs of simultaneous strikes.

For primes \(h=0\). P-2, prime squares and prime cubes have \(h=1\). A repeated triprime \(p^2r\) with \(r\ne p\) has \(h=2\). A squarefree triprime has \(h=3\). Indeed if \(u\) is the next prime after \(z\), then \(B<u^4\). For three ordered factors above the head, the largest is \(<u^2\) and is at most the product of the smaller two. Every distinct factor in such a triprime has proper square onset.

Let \(Q_{\rm sq}\) count the repeated triprimes. The prime count \(K\) is exactly
\[
                       K=M_0-M_1+\frac{2M_2+Q_{\rm sq}}3 .
\]
It is enough to check the four possible values of \(h\). For the binary Geode with argument \(fh(q)\), the integrated first two layers are \(G_1=2M_1\) and \(G_2=5(M_1+2M_2)\). Equivalently \(15K=15M_0-10G_1+G_2+5Q_{\rm sq}\). The two layers alone can coincide on windows with different prime counts. At head 3 the equally long windows \([239,325]\) and \([329,415]\) both have \((M_0,M_1,M_2)=(30,18,3)\), whereas \(Q_{\rm sq}=3,0\) and \(K=15,14\), respectively.

On the historical \(N=10{,}000,\ j=31,\ldots,60\) test, the conventional second/first-order canonical upper was \(-47{,}109\). A bound using the rank restriction gives \(-68{,}813\). Resolving the square face gives **\(-74{,}283\)** with no triple-intersection query, reproducing the old fourth/third-order upper. Units here are \(\log(2)/256\). This historical comparison uses its 97-head; it meets the required fourth-power cutoff. The full-shell proof below uses adaptive fourth-root heads.

### What holds for all large \(N\)

Write \(U=N^2+2N\), use the mission cutoff \(q>N^\beta\), and set \(B_j=\lfloor U/j\rfloor\). For a counted \(q=p^2r\), both primes exceed \(q^{1/4}>N^{\beta/4}\). Its physical product \(m=jq\) lies in \((N^2,U]\) and \(p^2\mid m\). For a fixed \(m,p\), the possible distinct primes \(r>N^{\beta/4}\) dividing \(m/p^2\) are \(O_\beta(1)\), since their product divides \(m\). Each fixes \(j\).

For \(p\le N^{2/3}\), there are at most \(2N/p^2+1\) such \(m\) per \(p\). Summing even over all integers \(p>N^{\beta/4}\) costs \(O_\beta(N^{1-\beta/4}+N^{2/3})\). For \(p>N^{2/3}\), write \(m=p^2 t\). There are \(O(N^{2/3})\) possible \(t\), and for fixed \(t\) the interval \((N/\sqrt t,\sqrt{U/t}]\) has length less than one. Hence
\[
             \sum_jQ_{{\rm sq},j}\ll_\beta N^{1-\beta/4}+N^{2/3}.
\]
Both the physical-square and the cofactor-window counting orders agree on every \(j\) in seven benchmark shells through 250,000.

When \(\max_j|a_j|=N^{o(1)}\), weighting by \(\log(U/j)\) preserves this power saving. Combining it with the existing within-window log error \(\le4\max_j|a_j|\) gives, for the mission’s \(\beta\in[9/8,8/7)\),
\[
 D(N)=\sum_{j\ge2}a_j\left[\left(M_{0,j}-M_{1,j}
       +\tfrac23 M_{2,j}\right)\log(U/j)-|J_j|\right]
       +O_\beta\!\left(N^{1-\beta/4+o(1)}\right).
\]
The moments vanish on windows containing no integer. The geometric length retains the actual real endpoints. The worst exponent in this range is **\(23/32\)**. This is an all-scale reduction in intersection order. The signed combination of head size, single strikes and pairs still needs a uniform upper bound below \((2-\eta)N\).

## Block improvement from shared physical phases

At \(23\#\), three divisor components \(13,91,143\) on the head residue \(j\equiv0\bmod30\) attain their separate minima at \(j\bmod13=1,2,6\), respectively. They cannot all occur. Gluing the three inputs along their common residue before minimizing supplies an exact local saving. A four-component join retains another compatibility. This use of the face topology changes which configurations are feasible; it leaves the original divisor weights intact.

| \(53\#\) receiver, fixed prefix and grid | Separate extrema | Three-component join | Four-component join |
|---|---:|---:|---:|
| Direct prime mass at \(c=1.0042\) | −102,422 | **214,608** | **384,632** |
| Full net at \(c=1.00921\) | −339,001 | **77,357** | **300,653** |
| Full net at \(c=1.0092\) | −492,217 | −75,862 | **147,431** |

All entries are directed lower ticks of \(10^{-10}\) in their respective block normalizations. The net spends the full \(R_N+2F_N+Q_N\) native debit. \(53\#\) exceeds \(2^{64}\); the computation uses residue fibers and coefficient lists. The positive margins apply to every sufficiently large fixed-ratio block through the existing receiver. The calculation gives no threshold for a specified individual shell. The three-component join alone makes the full margin positive at 1.00921; the four-component join makes it positive at 1.0092. Adjacent tested ratios 1.0041 direct and 1.0091 net remained uncertified.

## Using the package

`set_tests/` contains the complete earlier set-cardinality refactor, its source-limit audit and its own checksum manifest. `geode/` contains the new wave reduction, native source inventory, paired species tests and block joins. From the extracted root use **`python3 verify.py`** for the Geode supplement and both manifests, or **`python3 verify.py --all`** to rerun the underlying set-cardinality release as well. New code is research Python and exact arithmetic. Where a test replaces individual weighted addresses with an enclosure, its receipt states the endpoints. The local team’s Lean tree has been left available for its ongoing formalization.

**Next proof target.** Apply the existing Flicker prefix/strike decomposition to the signed **pair-intersection** sum above, preserving \(j\), proper onsets, both original endpoints and shared residues. A proof of a fixed linear saving there discharges the square-branch error for sufficiently large \(N\). On Goldbach, a face integral whose independent lower bound survives the two composite debits could enter the native strict-margin receiver. The equality reading an already-known face count back from its moments, by itself, supplies no donor lower bound.

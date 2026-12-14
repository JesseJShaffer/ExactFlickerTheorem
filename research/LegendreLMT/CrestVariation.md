# Exact variational factorial crests

The Phase 2 17-primorial Bareiss continuation improves the net block ratio to \(1.064\) and the prime-only block ratio to \(1.034\). [Fraction-free solve, invariant interval and block proofs](PhaseTwoWaves.md)

Use a squarefree period \(W\) and coefficients \(b_d\) on its divisors. Impose \(b_1=1\), \(\sum_d b_d/d=0\) and \(a_j=\sum_{d\mid j} b_d=0\) for \(2\le j<j_0\). This system suppresses the first correction through \(j_0-1\). Take \(j_0\) at most the first prime outside the chosen bank. For each divisor \(d<j_0\), triangular inversion of the jump condition then gives \(b_d=\mu(d)\). 

## Exact minimum energy

Write \(x_d=b_d/d\). The centered variance of \(w(j)=\sum_d b_d\lfloor j/d\rfloor\) over the period is

\[
\mathcal E(x)=\frac1{12}\sum_{d,e\mid W}x_d x_e\left(\Bigl(\prod_{p\mid d,\ p\mid e}p\Bigr)^2-1\right).
\]

Indeed the zero-slope equation gives \(w(j)=-\sum_d b_d\{j/d\}\). For two \(d,e\), let \(g\) be their common prime product. Conditional on the common slot \(r=j\bmod g\), their reduced residue coordinates run independently. Over \(de/g\) consecutive addresses every compatible pair occurs once, since equality in the two residues fixes the address modulo \(de/g\) and the number of compatible pairs equals \(de/g\). The conditional means of \(j\bmod d\) and \(j\bmod e\) differ from their unconditional means by \(r-(g-1)/2\). The covariance is therefore \((g^2-1)/12\). This computes the Gram matrix by shared prime subsets.

Eliminate \(x_W=-\sum_{d\ne W}x_d\). For each free divisor the feasible variation adds one to \(x_d\) and subtracts one from \(x_W\). The Gram matrix in those directions has entries \(G_{de}-G_{dW}-G_{We}+G_{WW}\), where \(G_{de}=g^2-1\). It is positive definite. Zero centered energy would make the crest constant, and its value at zero fixes that constant at zero. Triangular inversion at the divisors of \(W\) then gives the zero coefficient vector. The normal equations therefore have a unique rational solution. The verifier checks stationarity exactly and recomputes the same variance directly from all the period's physical heights. The finite identity \(\mathcal E(w+v)=\mathcal E(w)+\mathcal E(v)\) at a stationary crest is in Lean. [Variation theorem](CofactorPhase.lean) · [Exact matrices and coefficient pairs](receipt_crest_energy.json)

Apply the same signed prefix envelope to the optimized banks. The comparison holds the previous head and species charges fixed. Natural logs enter \(A_W=-\sum b_d\log(d)/d\) through directed rational bounds. The solver itself uses exact rational Gaussian elimination.

| Bank | First correction | Height span | \(A_W\), approximate | Certified shell-index ratio |
|---|---:|---:|---:|---:|
| Historical 30 | 6 | \(1\) | 0.921292 | 1.16 |
| Minimum variance 30 | 6 | \(8/5\) | 0.952506 | 1.17 |
| Historical 210 | 10 | \(2\) | 0.995463 | 1.11 |
| Minimum variance 210 | 10 | \(422/175\) | 0.987644 | 1.12 |
| Historical 2310 | 13 | \(29/12\) | 1.027938 | 1.09 |
| Minimum variance 2310 | 13 | \(25282/8085\) | 1.004076 | 1.10 |
| Minimum variance 30030 | 17 | \(1029257206/233874641\) | 1.039359 | 1.08 |

In particular, every sufficiently large block \([X,\lfloor1.08X\rfloor)\) contains a shell with positive exact margin. Smaller variance alone does not order the block certifiers. The prefix envelope also reads the crest span, calibration and signed weights by quotient. A variance control on a single shell would have to bound the differences of physical mass in the cofactor classes. For any bank-independent cofactor mass \(H(r)\) collected in residue \(r\), the signed sum obeys the exact summation-by-parts identity

\[
\sum_{r\bmod W} (w(r)-w(r-1))H(r)
=\sum_{r\bmod W}(w(r)-\overline w)(H(r)-H(r+1)).
\]

This is the finite quantity to compare with the optimized norm. The Beurling–Selberg analogy concerns a different continuous objective, with an integral error and a bandwidth constraint on the majorant or minorant. The rational covariance optimization here imposes neither of those constraints. [Block envelope](WiderCrests.md) · [Comparison and lower margins](receipt_crest_energy.json)

## Prescribed shells

The verifier replays physical source marks with their exact depths, retains their factorial grid and quotient coordinates, and recovers the terminal prime after the common square cutoff. It reads the old credit labels and pairs a charged incidence with opposite weight on the **same prime source**. The remaining labels are partitioned by one or two large factors counted with multiplicity, and the one-factor weight is split at \(q=N\) and again at \(q=N^{9/8}\).

For a consecutive opposite-sign cofactor pair \((a,b)\), the test adds the positive part of its signed upper sum and keeps any unpaired positive contributions. This gives an upper bound on the signed mass of the one-factor sector. It improves on summing the positive rails alone. The test uses only disjoint cofactor pairs. Both physical windows stay in the ledger.

At \(N=48{,}925\), the period-30 raw source clips with \(Y<q\le N\) have 719 negative, 1,773 zero, and 646 positive signs. After matching and keeping only one-factor addresses the signed weight divided by \(N\) lies in \([-0.196333,-0.196332]\) for \(Y<q\le N\) and \([-0.344502,-0.344501]\) for \(q>N\). The further late-sector split is \([-0.127382,-0.127381]\) at period 30 and \([0.078193,0.078194]\) at period 2310.

The observed paired upper bound divided by \(N\) on that shell decreases from \(1.258278\) with the original period-2310 crest to \(1.140083\) after minimizing variance. It remains below the normalized drift after the observed species debit is added. The same test with the truncated Dirichlet inverse at \(K=30\) and \(64\) exceeds the drift on that shell and on shells \(4000\) and \(14400\). The exact signed weights themselves still satisfy the tested threshold there. The receipt retains these failures of the paired bound. [Per-shell source splits and pair budgets](receipt_crest_energy.json)

## Growing Dirichlet inverse

The inverse coefficients \(\gamma_d\) from the period-30 jump sequence have a useful absolute bound. If \(n=uv\) with \(u\) coprime to 30 and \(v\) supported on \(2,3,5\), the Dirichlet inverse factors as \(\gamma_n=\mu(u)\gamma_v\). In the three formal local variables \(x,y,z\), its smooth part is

\[
\frac{(1-x)(1-y)(1-z)}{1-x-y-z+xyz}
=\frac{1}{1-H},\qquad
H=\frac{xy}{(1-x)(1-y)}+\frac{xz}{(1-x)(1-z)}
+\frac{yz}{(1-y)(1-z)}+\frac{xyz}{(1-x)(1-y)(1-z)}.
\]

All smooth coefficients are nonnegative. At \(x=1/2,y=1/3,z=1/5\), \(H=1\). Substituting \(p^{-s}\) shows \(H(s)\le 6^{1-s}\) for \(s>1\) since the first contributing integer is six. With \(s=1+1/\log(2K)\) it follows that \(\sum_{v\le K}\gamma_v/v=O(1+\log K)\) on the smooth part. Multiplying by the harmonic bound on the coprime factor gives

\[
\sum_{d\le K}\frac{|\gamma_d|}{d}=O((1+\log K)^2),
\qquad
V_K\le\sum_{d\le K}|\gamma_d|=O(K(1+\log K)^2).
\]

Here \(V_K\) is the height span of the actual truncated crest \(\sum_{d\le K}\gamma_d w_{30}(\lfloor j/d\rfloor)\). The drift is \(A_{30}\sum_{d\le K}\gamma_d/d\), and the first \(K\) cofactor marks above one vanish exactly. For the scaled \(d\)-th bank, all powered marks carry absolute weight \(O((U/d)^{1/3}\log U)\). For prime bases up to that cube floor use one crest unit per rung. For larger bases only a square can enter, and for each cofactor \(j\le(U/d)^{1/3}\) there is at most one square base because consecutive squares multiplied by \(dj\) are more than \(2N\) apart once above \(N^2\). Thus the whole weighted powered error is \(O(U^{1/3}K^{2/3}(1+\log K)^2\log U)\). With \(K=1+\lfloor\sqrt h\rfloor\) this is \(o(N)\), as are \(V_K N/h\) and \(V_K B_N\log U\). For the \(F,Q\) incidence comparison, their cofactor factors eventually all exceed \(K\) and 5, so each charged mark still has coefficient \(+1\).

This gives a growing exact prefix with errors that can be removed uniformly from the small-source, powered and two-large parts. The medium-source reciprocal estimate also applies at this growth rate. The surviving late signed sum and its relation to the species debit remain the pointwise target. [Prefix inverse](WiderCrests.md) · [Late-source reduction](PointwiseTail.md)

The reciprocal estimate permits a larger growing prefix when used on the total signed sum before splitting by factor count. Take \(K=\lfloor N^{1/200}\rfloor\). Its bank divisors are at most \(30K\), with total coefficient mass \(O(K(1+\log K)^2)\). Use the direct per-source height bound up to \(N^{1/10}\), costing \(O(V_K N^{1/10})=o(N)\). Above that, apply the reciprocal estimate on each endpoint and bank divisor up to \(N^{9/8}\). In the estimate from [PointwiseTail.md](PointwiseTail.md) the first three exponents remain \(95/96,\ 15/16,\ 11/12\) and the fourth is at most \(59/60\). Even multiplying by the total coefficient mass and using the reciprocal estimate with \(\epsilon=1/1000\) leaves a power saving. The powered terms and factorial endpoint error are \(o(N)\) at this \(K\) as well. Consequently the only remaining signed sources lie in

\[
N^{9/8}<q\le U/(K+1),\qquad K<j\le U/N^{9/8}.
\]

Their weight uses the exact physical quotient and source labels. The comparison has the variable drift \(2A_K N\). The growing-prefix argument alone does not give a positive lower bound on that drift or a uniform upper bound on the late signed weight.

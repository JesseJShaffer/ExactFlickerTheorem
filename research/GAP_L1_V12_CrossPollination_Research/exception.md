# An exceptional-set bound for GAP-L1

**Result.** Fix a weight system and cutoff for which the square-shell bridge holds with error \(R(N)=o(N)\) over all integer \(N\). For every fixed \(\varepsilon>0\) there exists \(\delta_\varepsilon>0\) such that
\[
\#\{X\leq N\leq 2X:S_W(N)>(2A_W-\delta_\varepsilon)N\}
 \ll_{\varepsilon} X^{\,7/50+\varepsilon}.
\]
The threshold for \(X\) may depend on the bank and the cutoff through the bridge error. This establishes a power bound on the exceptional set. It permits infinitely many exceptional shells.

**External input.** Olli Järviniemi's *On large differences between consecutive primes*, arXiv:2212.10965v2, Theorem 3.2, equation (3.6), PDF page 11, gives the following for \(c=1/2\). Fix \(\nu>0\). There exist \(C,d_0>0\) such that, for sufficiently large \(x\), any pairwise disjoint family of closed intervals \([m,m+\sqrt m]\) with integer left endpoints \(x\leq m\leq2x\) and
\[
\pi(m+\sqrt m)-\pi(m)\leq d_0\sqrt m/\log x
\]
has cardinality less than \(C x^{7/100+\nu}\). The constants may depend on \(\nu\) and are independent of \(x\). The interval notation is closed for testing disjointness. The prime count is open on the left and closed on the right. The dyadic restriction applies only to the starting point. Theorem 3.2 supplies a count of low-prime intervals, which is the part used here. [Theorem 3.2](https://arxiv.org/pdf/2212.10965v2#page=11)

**Transfer.** Use two physical-coordinate bands \(x=X^2\) and \(x=2X^2\), assigning an endpoint to one band if necessary. Every square \(m=N^2\), \(X\leq N\leq2X\), lies in at least one band. The closed test intervals \([N^2,N^2+N]\) are disjoint since \(N^2+N<(N+1)^2\). Their prime-counted parts sit inside \(I_N=(N^2,N^2+2N]\). If a test interval exceeds the theorem's low-count threshold, each counted prime exceeds \(N^2\geq x\). Multiplication by \(\log x\) gives
\[
\vartheta(N^2+2N)-\vartheta(N^2)>d_0N.
\]
The exceptional count over the two bands is therefore at most
\[
C\big((X^2)^{7/100+\nu}+(2X^2)^{7/100+\nu}\big)
\ll_\nu X^{7/50+2\nu}.
\]
Write the bridge as \(S_W(N)=2A_WN-\Delta\vartheta(N)+R(N)\). Choose \(X\) large enough that \(|R(N)|\leq d_0N/2\) for every \(N\geq X\). Set \(\nu=\varepsilon/2\) and \(\delta_\varepsilon=d_0/2\). Every index outside the two sparse sets satisfies the target inequality with this constant.

**Verification scope.** The external theorem is stated unconditionally. Its proof invokes the article's sieve estimates and a finite computer calculation. The introduction identifies the common proof of Theorems 1.1 and 3.2, and the \(c=1/2\) calculation reports an upper bound of 0.991 for the sieve loss, strictly below one. The arXiv record lists v2 of December 29, 2022 and supplies the ancillary computer programs. The author's research list links the same preprint. These sources were checked for a correction or withdrawal and none was located there. This check verifies the statement, units, version and transfer. The original computer calculation was not independently replayed and this is not a Lean verification. [Preprint and ancillary files](https://arxiv.org/abs/2212.10965) · [Author's research list](https://ollij.fi/research/)

The error hypothesis for a growing weight system needs separate uniform justification.

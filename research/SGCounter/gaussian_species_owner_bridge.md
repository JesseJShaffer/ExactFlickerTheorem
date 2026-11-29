# Gaussian Exact Species and the ordinary squarefree owner sum

Let \(M(X)=\sum_{1\le n\le X}\mu(n)\), with the physical upper endpoint included. The Gaussian norm gives a second way to read this very sum. On the part with primitive direction of norm \(m\le X^{1/3}\), the signed contribution is \(O(\sqrt X\log(2X))\) for every \(X\ge1\). The estimates below use the classical Erdős–Turán and van der Corput inequalities. They are paper derivations. The accompanying integer replay checks their underlying identities. The full large-direction sum still requires cancellation.

## Which addresses carry the species

Use nonzero Gaussian integers \(z=x+iy\) modulo the four units, keeping conjugate primes distinct when they are nonassociate. The four choices of unit give the same exponent table. Gaussian integers form a Euclidean domain, so each orbit has a unique multiset of prime factors up to associates. Apply the existing Fine-14 branches to these Gaussian prime depths. In particular, P_B can contain more than two singleton sources. The current Lean function that populates the classifier takes a natural-number address. The project has a separate Gaussian integer structure with conjugation and multiplicative norm. [Fine-14 classifier](../../ExactSpecies/ExactSpecies_canonicalDefinitions.lean) · [Gaussian arithmetic](../../Topologies/Domains/SignedIntegerDomains.lean)

The physical divisibility pulse for \(\pi^e=A+iB\) has exact integer coordinates. For \(v=A^2+B^2\), form the two quotient/remainder divisions of \(Ax+By\) and \(Ay-Bx\) by \(v\). Both remainders vanish exactly when \(\pi^e\mid z\), and the two quotients then give \(z/\pi^e\). The multiplication matrix has determinant \(v\), so one in \(v\) lattice classes belongs to this pulse. At norm five, \(2+i\) and \(2-i\) have different pulse lines \(y\equiv-2x\) and \(y\equiv2x\bmod5\). Their intersection is \(5\mathbb Z[i]\). Thus norm 25 has three orbits, namely \(5\) of species P_B and \((2+i)^2,(2-i)^2\) of species SQ_A. Keeping each lattice address until after classification preserves these differences.

For a negative fundamental discriminant \(\Delta\), use nonzero integral **ideals** to retain unique prime-ideal factorization. The coefficient \(a_\Delta(n)=\sum_{d\mid n}\chi_\Delta(d)\) counts ideals of norm \(n\), and the Dirichlet series on \(\Re s>1\) is \(\zeta(s)L(s,\chi_\Delta)\). A single principal norm form can miss entire ideal classes. For example, for \(\Delta=-20\) there are two ideals of norm 3, \((3,\sqrt{-5}\pm1)\), whereas \(a^2+5b^2=3\) has no integer solution. In the Gaussian case the four associates account for the factor of four between raw nonzero lattice points and ideals. Here the kernel's PrimeEX series divides the ordinary series by \(\zeta(2s)\), corresponding to retaining Cartesian-primitive orbits. The separate Siegel theorem still takes two sign assumptions on its Mellin input. [Epstein coefficients](../../RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean) · [Ordinary and PrimeEX series](../../RiemannHypothesis/Research/CompletePrimeExSmoothFlickerSiegelWeld.lean) · [Siegel hypotheses](../../RiemannHypothesis/Research/EpsteinZeroSlackContractDischarge.lean) · [Scholl, ideal classes and Epstein zeta](https://www.dpmms.cam.ac.uk/~ajs1005/modular/ACNF.pdf#page=3)

## Projecting onto the rational owner ledger

Write \(\chi=\chi_{-4}\), \(\mu_K\) for the ideal Möbius function in \(\mathbb Z[i]\), and \(b(n)=\sum_{NI=n}\mu_K(I)\). An ideal contributes zero when a source repeats and otherwise contributes \((-1)^{\#\text{sources}}\). At a rational prime \(p\), write \(t=p^{-s}\). The local polynomials for \(b\) are \((1-t)^2\) at split primes, \(1-t^2\) at inert primes, and \(1-t\) at 2. Multiplication by the local factor for \(\chi\) gives \(1-t\) in every case. Consequently \(b*\chi=\mu\) coefficient by coefficient, where \(*\) denotes Dirichlet convolution. The physical quotient obeys
\[
 Q(k)=\sum_{t\le k}\chi(t)={\bf1}_{k\bmod4\in\{1,2\}},\qquad
 M(X)=\sum_{n\le X}b(n)Q(\lfloor X/n\rfloor).
 \tag{1}
\]
This returns exactly the rational LPF owner balance \(1-\pi(X)-\sum_{p\le\sqrt X}B_p^{(1)}(X)\). It works on a clipped divisor row as well. In the existing factorial strip \(D/p<u\le D,\ u\mid g/p\), replace \(\mu(u)\) by \(\sum_{jk=u}b(j)\chi(k)\), preserving the cofactor and both endpoints. A rational prime gives \(-2+1=-1\) at a split prime, \(0-1=-1\) at an inert prime and \(-1+0=-1\) at the ramified prime. Thus the singleton and multisource coefficients return to the original signed ledger. The mod-four input in (1) is the physical quotient. The existing quarter-turn rotor reads the multiplicity \(\Omega\) of the natural factorization, and the negative-square bridge characterizes the image of a centered complex coordinate. [Physical divisor strip](factorial_owner_balance.md) · [Natural quarter-turn rotor](../../ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean) · [Spectral coordinate identity](../../RiemannHypothesis/ComplexBridge/NegativePseudoPrimeSpectralBridge.lean)

## Primitive direction and Cartesian content

Write \(z=h z_0\), where \(h=\gcd(|x|,|y|)>0\), \(z_0\) is primitive, and \(m=N(z_0)\). For \(\mu_K((z))\ne0\), \(h\) must be odd and squarefree. The primitive norm \(m\) must be squarefree and supported on primes \(1\bmod4\) and possibly 2, with \((h,m)=1\). Conversely these conditions, for a primitive \(z_0\) of the given norm, suffice. Indeed an inert factor in \(z_0\), both orientations of a split factor in \(z_0\), or two factors above 2 would divide both Cartesian coordinates by a rational prime. A repeated single orientation would make the ideal Möbius value zero. A split prime in \(h\) contributes both orientations once and sign \(+1\), an inert prime contributes one and sign \(-1\). This proves
\[
 c(m)=2^{\omega_{\rm split}(m)}\quad\text{on the eligible }m,\qquad
 \mu_K((h z_0))=\mu(m)\chi(h).
\]
Set \(c(m)=0\) on all other \(m\), with \(c(1)=1\). Write \(S_m(Y)=0\) for \(Y<1\). Summing (1) by these physical coordinates yields
\[
 M(X)=\sum_{m\le X} c(m)\mu(m)\, S_m(X/m),\qquad
 S_m(Y)=\sum_{\substack{h^2t\le Y\\(h,m)=1}}\mu^2(h)\chi(h)\chi(t).
 \tag{2}
\]

## Uniform bound for the small primitive directions

First put \(V(Z)=\sum_{a^2t\le Z}\chi(a)\chi(t)\), zero for \(Z<1\). In (2) expand \(\mu^2(h)=\sum_{d^2\mid h}\mu(d)\), put \(h=d^2j\), and expand the condition \((j,m)=1\) over \(e\mid m\). Complete multiplicativity of \(\chi\) gives the finite identity
\[
 S_m(Y)=\sum_{(d,2m)=1}\mu(d)
          \sum_{e\mid m}\mu(e)\chi(e)\,V(Y/(d^4e^2)).
 \tag{3}
\]

For \(Z\ge1\), let \(B=\lfloor Z^{1/3}\rfloor\). The rectangle \(a,t\le B\) is contained in \(a^2t\le Z\), and at least one coordinate of every admissible pair is at most \(B\). Therefore
\[
 V(Z)=\sum_{a\le B}\chi(a)Q(\lfloor Z/a^2\rfloor)
     +\sum_{t\le B}\chi(t)Q(\lfloor\sqrt{Z/t}\rfloor)-Q(B)^2.
 \tag{4}
\]
The trivial bound here is \(O(Z^{1/3})\). We obtain \(O(Z^{1/4})\) by using the two phases. For \(F(n)=Z/n^2\) or \(F(n)=\sqrt{Z/n}\), the condition is exactly \(\{F(n)/4\}\in[1/4,3/4)\), including values on the integer seams. Pay \(O(Z^{1/4})\) for \(n\le Z^{1/4}\). In the rest, take dyadic intervals starting at \(N=Z^{1/4}\) and clip the last interval at \(B\). Within \(N<n\le2N\), split the odd integers into \(n=4j+1\) and \(4j+3\). The interval-length main terms cancel to within one. For each progression and each integer \(\ell\ge1\), the second derivative of \(\ell F(4j+r)/4\) has absolute size comparable to \(\ell F(N)/N^2\) throughout. The second-derivative test bounds the exponential sum by
\[
 O\!\left(\sqrt{\ell F(N)}+\frac{N}{\sqrt{\ell F(N)}}\right).
\]
Apply the Erdős–Turán interval discrepancy inequality with harmonic cutoff \(H=\max(1,\lfloor(N^2/F(N))^{1/3}\rfloor)\). In this range \(N^2\ge F(N)\) for both phases. The bound on the signed block is
\[
 O\!\left(1+(NF(N))^{1/3}+\frac{N}{\sqrt{F(N)}}\right).
\]
For the first phase the two variable terms are \(Z^{1/3}N^{-1/3}\) and \(N^2/\sqrt Z\). Their geometric sums are \(O(Z^{1/4}+Z^{1/6})\). For the second they are \(Z^{1/6}N^{1/6}\) and \(Z^{-1/4}N^{5/4}\), with sums \(O(Z^{2/9}+Z^{1/6})\). The constant per block costs \(O(\log(2Z))\). This proves \(|V(Z)|\ll Z^{1/4}\). [Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf) · [Erdős–Turán inequality, Lemma 2.7](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70519)

In (3) the \(d\)-sum costs at most a harmonic sum through \(Y^{1/4}\). Thus, uniformly in \(m\) and \(Y\ge1\),
\[
 |S_m(Y)|\ll Y^{1/4}\log(2Y)\sum_{e\mid m}e^{-1/2}.
\]
The geometric input for the outer sum is elementary. The disk of norm \(\le L\) contains \(O(L)\) lattice points for \(L\ge1\), so \(\sum_{m\le L}c(m)\ll L\). If \(c(m)>0\) and \(m=ek\), then \(c(m)=c(e)c(k)\) because \(m\) is squarefree. Consequently
\[
 \sum_{m\le L}c(m)\sum_{e\mid m}e^{-1/2}
 \ \le\ \sum_{e\le L}c(e)e^{-1/2}\sum_{k\le L/e}c(k)
 \ \ll\ L\sum_{e\ge1}\frac{c(e)}{e^{3/2}}\ \ll\ L .
\]
Partial summation against \(m^{-1/4}\) proves, for \(1\le L\le X\),
\[
 \left|\sum_{m\le L}c(m)\mu(m) S_m(X/m)\right|
 \ll X^{1/4}L^{3/4}\log(2X).
 \tag{5}
\]
Taking \(L=X^{1/3}\) gives the stated square-root bound up to one logarithm. The cube root here truncates the primitive direction coordinate in a signed estimate. Physical prime powers continue to enter at their exact onsets.

## Folding the same sign back into the primorial prefix

Take \(P=2\prod_{p\le w,\ p\equiv1(4)}p\). These are the rational primorial sources that can occur in a primitive direction. For each content \(h\) define its finite quotient wave
\[
 K_{P,h}(k)=\sum_{\substack{d\mid P\\(d,h)=1}}\mu(d)c(d)\,Q(\lfloor k/d\rfloor).
\]
Its period divides \(4P\). Each new eligible split prime \(p\nmid h\) changes the wave from \(K(k)\) to \(K(k)-2K(\lfloor k/p\rfloor)\). For \(P=2\) and odd \(h\), the wave at \(k=0,\ldots,7\) is \((0,1,0,-1,-1,0,1,0)\), repeating with period eight. In particular the physical bin with quotient 2 cancels in this fold.

Factor each eligible \(m=dv\) in (2), where \(d\mid P\) and \((v,P)=1\). The result is exactly
\[
 M(X)=\sum_{\substack{h^2v\le X\\(h,v)=1,\ (v,P)=1}}
     \mu^2(h)\chi(h)c(v)\mu(v)\, K_{P,h}(\lfloor X/(h^2v)\rfloor).
\]
Define the contribution with \(v=1\) at physical endpoint \(Y\) by
\[
 F_w(Y)=\sum_{h^2\le Y}\mu^2(h)\chi(h)\,K_{P,h}(\lfloor Y/h^2\rfloor).
\]
Choose \(w=\lfloor\sqrt X\rfloor\). A surviving \(v>1\) must be a single split prime \(p>w\), since two such factors would give \(v\ge(w+1)^2>X\). Then \(h<p\), and every direction up to \(\lfloor X/p\rfloor\le w\) is already in the prefix. Hence \(F_w(X/p)=M(\lfloor X/p\rfloor)\). This gives a recursion directly on the original rational Mertens sum:
\[
 \boxed{\displaystyle
 M(X)=F_{\lfloor\sqrt X\rfloor}(X)
       -2\sum_{\substack{\sqrt X<p\le X\\p\equiv1\ (4)}} M(\lfloor X/p\rfloor).}
 \tag{6}
\]
The head is generated from the clipped quotient wave and the squarefree content signs. The prime term reads earlier values at physical quotient addresses up through \(\lfloor\sqrt X\rfloor\). For example, every split prime in \((X/2,X]\) has coefficient \(-2M(1)=-2\) for \(X\ge4\). Bounding the head and its coupled prime sum to square-root accuracy remains a separate estimate. Equation (5) and this prefix fold repartition the same addresses, so their signed credits cannot simply be added.

At \(X=10,000\), the head \(F_{100}(10,000)\) is \(-115\) and the signed prime correction is \(+92\), giving \(-23\). The replay checks the contribution separately for each residual prime, at \(1\le X\le128\) and at \(X=10,000\). It also tests two fixed prefixes, \(w=2,13\), at the same endpoints.

## The surviving terms

Throughout the remaining range \(m>X^{1/3}\), the Cartesian content satisfies \(h<X^{1/3}\). In particular the entire band \(X/3<m\le X\) has \(h=1\) and quotient 1 or 2, so its contribution is precisely
\[
 \sum_{X/3<m\le X}c(m)\mu(m).
\]
Both conjugate orientations of each split prime have the same sign here. Terms from the rest of (2) can still cancel this band. An estimate on the **combined** large-direction sum of order \(O_\epsilon(X^{1/2+\epsilon})\), for all \(X\), would supply the missing ordinary Mertens estimate. Equation (5) does not give that estimate. A stronger approach would bound the signed primitive count alone. Its Euler product is \((1-2^{-s})\prod_{p\equiv1(4)}(1-2p^{-s})\) on \(\Re s>1\). The quotient of \(1/(\zeta(s)L(s,\chi))\) by this product has split local factor \(1+t^2/(1-2t)\), inert factor \(1-t^2\), and ramified factor 1. The quotient and its inverse have absolutely convergent Euler products on \(\Re s>1/2\), since the smallest split prime is 5. A square-root bound for the signed primitive count alone would therefore exclude zeros there for both \(\zeta\) and \(L(s,\chi_{-4})\). This explains the cost of requiring that stronger intermediate estimate.

## Reproducible physical checks

Run `python3 -B check_gaussian_species.py` in this directory. Physical Gaussian division and an independent rational-prime enumeration agree on every Fine-14 multiplicity for norms 1 through 10,000. All 14 labels occur among 7,854 associate orbits. There are 4,338 primitive Gaussian-squarefree orbits. The quotient projection gives the ordinary \(M(X)\) at every one of the 10,000 endpoints. Direct orbit sums and the content formula agree at 302 endpoints for \(m\le X^{1/3}\), including both sides of perfect cubes in range. At \(X=10,000\) the sector is \(+9\), its complement is \(-32\), and \(M(X)=-23\). The unprojected Gaussian ideal sum is \(-4\). The finite replay checks coefficient, clipping, and sign conventions independently of (5). [Replay](check_gaussian_species.py)

# GAP-R2, the twisted reset and the PrimeEX receiver

## Results

Put \(Y=D^2, Z=D^8\), where \(-D<-3\) is fundamental, and let \(\chi=\chi_{-D}\). Write \(h=\sum_{Y<p\le Z,\,\chi(p)=1}1/p\). This investigation yields a signed late-prime receiver for \(h\), a positive PrimeEX receiver with exact multiplicity handling, and a conditional all-shell implication at exceptional-character scales. A lower bound \(h\ge c>0\) for all conductors remains open.

## 1. Exact character twist and its analytic budget

Let \(a_j=\sum_{d\mid(j,W)}b_d\) be the distributed bank's jump. Use \(W\) equal to the largest primorial at most \(D^{1/500}\) for sufficiently large \(D\); then \(B=\sum|b_d|=D^{o(1)}\). The identities also hold for fixed divisor weights. Define
\[
 \alpha_j=\chi(j)a_j,\quad Q(t)=\sum_{n\le t}\chi(n),\quad H=\sup_{t\ge0}|Q(t)|.
\]
The new crest equals \(\sum_{j\le t}\alpha_j=\sum_{d\mid W}b_d\chi(d)Q(t/d)\). It is bounded by \(BH\), including when \(D\) and \(W\) share primes. Indeed the corresponding coefficients of divisors noncoprime to \(D\) vanish. The jump is periodic modulo \(\mathrm{lcm}(D,W)\) and its sum over that period is zero by boundedness. For the primitive character one has \(H\ll\sqrt D\log(2D)\) by Pólya–Vinogradov. This estimate applies to the physical cumulative cofactor, without estimating characters on individual primes. [Character-sum estimate](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf)

The additive-log factorial projection and its harmonic version are, exactly,
\[
\begin{aligned}
 F_b^\chi(t)&=\sum_{d\mid W}b_d\chi(d)\sum_{m\le t/d}\chi(m)\log m
   =\sum_{p^e\le t}\chi(p)^e\log p\sum_{j\le t/p^e}\alpha_j,\\
 K_b^\chi(Y,Z)&=\sum_{d\mid W}\frac{b_d\chi(d)}d\sum_{Y/d<m\le Z/d}\frac{\chi(m)\log m}{m}\\
 &=\sum_{p^e\le Z}\frac{\chi(p)^e\log p}{p^e}
     \sum_{Y<jp^e\le Z}\frac{\alpha_j}{j}.
\end{aligned}
\]
Expand \(\log m=\sum_{p^e\mid m}\log p\), then set the cofactor \(j=dm/p^e\). No primality-density approximation enters these identities. The \(j=1,e=1\) contribution in the second identity is the desired signed harmonic log-prime mass. The outer character at the divisor is essential.

Fix \(0<\epsilon<1/2\), take \(V=D^{3/2-\epsilon}\), and set
\[
 T_\chi=\sum_{V<p\le Z/2}\frac{\chi(p)\log p}{p}
       \sum_{j\ge2,\ Y<jp\le Z}\frac{a_j\chi(j)}j.
\]
The error bounds below suffice on the specified growing bank.

| Discarded term | Absolute bound |
|---|---|
| \(K_b^\chi(Y,Z)\) | \(O(BH\log(2Z)/Y)\) |
| First powers \(p\le V\) | \(O(BHV\log(2V)/Y)\) |
| Proper powers \(p^e\le Y,\ e\ge2\) | \(O(BH\log^2(2Y)/\sqrt Y)\) |
| Proper powers \(Y<p^e\le Z,\ e\ge2\) | \(O(B\log(2Z)\log^2(2Y)/\sqrt Y)\) |

For the first bound, partial summation uses the decreasing function \(\log t/t\) beyond \(Y/d\ge e\) and interval character sums of size at most \(2H\). For \(m\le Y\) the cofactor sum over \(Y<jm\le Z\) has absolute value at most \(2BHm/Y\) by summation by parts. The total log-prime weight for \(p^e\le u,e\ge2\) is \(O(\sqrt u\log^2(2u))\). For \(m>Y\) use \(|a_j|\le B\) and sum the proper-power reciprocal tail by dyadic subdivision. The four costs are absolute \(o(1)\). The second is \(D^{-\epsilon+o(1)}\).

Since no prime in \((Y,Z]\) divides \(D\), the split weight is \((1+\chi(p))/2\). The classical elementary estimate \(\sum_{p\le u}\log(p)/p=\log u+O(1)\) follows from the factorial identity divided by \(\lfloor u\rfloor\), Chebyshev's upper bound, and the summable proper-power reciprocal correction. Consequently
\[
 2\sum_{Y<p\le Z,\ \chi(p)=1}\frac{\log p}{p}=6\log D-T_\chi+O(1)+o(1).
\]
A fixed margin \(T_\chi\le(6-\eta)\log D\) gives \(h\ge\eta/16-O(1/\log D)\). Conversely \(h\ge c\) gives \(T_\chi\le (6-4c)\log D+O(1)\). The medium cancellation in this estimate uses the harmonic factor and the macroscopic endpoints. It supplies no sign or strict bound on \(T_\chi\).

## 2. A positive PrimeEX receiver with all three Exact Species ranks

Use normalized \(r=1*\chi\) and \(r^{PX}(n)=\sum_{d^2\mid n}\mu(d)r(n/d^2)\). On primes its Euler factors give local coefficients \(2\) at every positive split-prime exponent, zero at every positive inert-prime exponent, and \((1,1,0,\ldots)\) on a ramified prime, including exponent zero. All coefficients are nonnegative. On the rough carrier there are no ramified primes and \(r^{PX}=2^{\omega}\) exactly when every prime factor splits. Set
\[
 T_{PX}=\sum_{Y<n\le Z,\ P^-(n)>Y}\frac{r^{PX}(n)}n.
\]
Since every factor exceeds \(Y\) and \(Z=Y^4\), every survivor has between one and three prime factors counted with multiplicity. Exact ownership gives
\[
 \boxed{\quad 2h\le T_{PX}\le 2h+2h^2+\tfrac43h^3+\tfrac23h/Y^2.\quad}
\]
The lower bound retains all split primes. For the upper bound lift the product upper clip on composites while keeping all factors in the true interval. At rank two the envelope has total \(2h^2\), with weights 4 on distinct pairs and 2 on squares. At rank three, the weights for three distinct, two distinct, and one distinct prime are 8, 4 and 2 respectively. Expanding \((4/3)h^3\) produces weights 8, 4 and 4/3. The difference on cubes is at most \((2/3)\sum_{p\text{ split}}p^{-3}\le (2/3)h/Y^2\). This proves that a positive uniform lower bound on the weighted rough carrier would settle GAP-R2. A finite cardinality or a lower bound that decays with \(D\) has a different strength.

The unrestricted physical mass can be computed analytically. Write \(\mathcal L=L(1,\chi)\). Dirichlet summation and the hyperbola identity give for all \(t\ge1\)
\[
 \sum_{n\le t}r(n)=\mathcal L t+O(\sqrt{Ht}+1).
\]
Indeed, first sum \(\chi(d)\lfloor t/d\rfloor\) through \(v=\lceil\sqrt{Ht}\rceil\); replacing the floors costs \(O(v)\) and extending \(\sum_{d\le v}\chi(d)/d\) to infinity costs \(O(tH/v)\). For larger \(d\), sum first on the other factor \(m\le t/v\); each resulting character interval costs at most \(2H\). Möbius-square convolution now gives
\[
 \sum_{n\le t}r^{PX}(n)=\frac{\mathcal L}{\zeta(2)}t+
 O\left(\sqrt t\,[\mathcal L+\sqrt H\log(2t)]\right).
\]
The main term uses \(\sum \mu(d)/d^2=1/\zeta(2)\); the Möbius tail is bounded absolutely, and the errors from \(d\le\sqrt t\) have harmonic growth. Partial summation at both shell endpoints yields
\[
 \sum_{Y<n\le Z}\frac{r^{PX}(n)}n=
 \frac{6\mathcal L\log D}{\zeta(2)}
 +O\left(\frac{\mathcal L+\sqrt H\log(2D)}{D}\right).
\]
In particular \(h\le(3/\zeta(2))\mathcal L\log D+o(1)\). The scalar factor survives dehydration exactly in the mean. This does not bound from below the mass left after the fourth-root roughness gate.

## 3. The octant correction and quantitative near-extinction

Write \(\Omega(n)\) for the number of prime factors with multiplicity and \(\omega(n)\) for the number of distinct prime factors. The pinned desert law is
\[
 \text{no split primes in }(D^2,D^8]\quad\Longrightarrow\quad
 \forall n\in Q3\text{ on the strict rough carrier},\quad 2^{\Omega(n)}-4=0 .
\]
Under the desert every prime factor of every rough address lies in the band and is inert. Hence Q1 and Q4 are empty, and a split-character address has an even number of inert factors. Since \(1\le\Omega\le3\), it has exactly two. Its least prime factor and its complementary factor are both inert, so it lies in Q3. Conversely an all-inert pair is in Q3. The greatest positive divisor at or below its square root is its least prime factor, on both the distinct-pair and square branches.

| Physical Q3 species | \(\Omega\) | \(\omega\) | \(2^\Omega-4\) | \(2^\omega-4\) | \(r^{PX}\) |
|---|---:|---:|---:|---:|---:|
| Two distinct inert primes (P-2) | 2 | 2 | 0 | 0 | 0 |
| Repeated inert prime (SQ-A) | 2 | 1 | 0 | −2 | 0 |
| Three distinct factors, two inert and one split, least factor inert | 3 | 3 | 4 | 4 | 0 |
| Inert least factor repeated and a larger split prime | 3 | 2 | 4 | 0 | 0 |

The last two branches require split supply. At \(D=4\) the actual Q3 addresses \(19\cdot23=437\) and \(19^2=361\) exhibit both desert-compatible moments. The address \(19\cdot23\cdot29=12673\) has two inert factors and the split factor 29, and \(19^2\cdot29=10469\) exhibits the repeated rank-three branch. For every example the first factor is inert and its cofactor is inert. Thus Q3 alone does not impose the rank-two moment on all actual addresses. Conversely an all-split prime power \(p^e\) always retains \(r^{PX}(p^e)=2\) for each positive exponent, from the split Euler factor.

On the whole subwindow \(D^2<n\le D^4\) with \(P^-(n)>D^2\), a composite would have \(n\ge P^-(n)^2>D^4\). Every address here is therefore prime and the cofactor is 1, whose character is +1. **Unconditionally Q3 is empty, and every split survivor is a Q1 prime.** The independent subwindow replay compares the full rough address sets to segmented prime sets. For \(D=4\) it found 48 rough primes, 22 split Q1 primes, and zero Q3 addresses. For \(D=7\) the corresponding counts were 342, 168, and zero. This argument imposes no desert assumption on either conductor.

For quantitative near-extinction set
\[
 \Phi^*(n)=2^{\omega(n)}-4+2\,\mathbf1_{n=p^2,\,\chi(p)=-1}.
\]
This distinct-factor score agrees with the pinned zero multiplicity score on each of the two desert Q3 branches. At finite positive \(h\), put \(s=\sum_{Y<p\le Z}1/p=\log 4+o(1)\) by Mertens' theorem. The reciprocal mass of every rough address with at least one split prime factor is bounded by
\[
 h\left(1+s+\tfrac12(s^2+s/Y)\right).
\]
Choose a split prime factor and remove it. The residual has rank zero, one or two, and the unordered rank-two reciprocal envelope is \((s^2+\sum p^{-2})/2\). This upper bound applies to the whole Q1/Q4 right half-plane. On split rough slots, each of the reciprocal-weighted absolute moments \(|\Phi^*|\) and \(|2^\Omega-4|\) is bounded by four times that amount. Both vanish on the two all-inert rank-two branches; every remaining split slot requires at least one split factor.

Matomäki and Merikoski give a precise zero-quality bound on the same carrier. Write \(\beta_0=1-1/(\eta_z\log D)\) for a real zero of the primitive character and assume \(\eta_z\ge10\). In their Lemma 2.2 use \(z=D^2\), hence \(v=2\), and upper limit \(D^8\). Their nonnegative arithmetic function \(\lambda=1*\chi\) is 2 on every split prime. The lemma implies for an absolute constant \(C\)
\[
 h\le C(66/\eta_z+8/D^2).
\]
In detail, the ratio of endpoint logarithms is 4. The three terms in their rough-mass estimate are \(1/(4\eta_z)\), \(8/\eta_z\), and \(1/D^2\). Multiply by \(4^2\) and divide by 2. The native right-half-plane and corrected moment therefore have harmonic leakage \(O(\eta_z^{-1}+D^{-2})\). A uniform GAP-R2 bound would exclude unbounded zero quality for negative conductors. This is an outstanding mathematical input. [Matomäki–Merikoski, Lemma 2.2](https://arxiv.org/pdf/2112.11412#page=8)

## 4. What the scalar zero collar transmits to a quadratic contraction

The actual GRH46 theorem requires a continuous log-coordinate profile bounded by \(K e^{-|t|/2}\), its stated Möbius-square transport, and \(1/2<\sigma<1\). At these parameters multiplication of the scalar moment by \(\zeta(2\sigma)^{-1}>0\) preserves its sign. The native Run 24 contraction equivalence assumes \(x^TD_+x>0\). To pair them explicitly, take \(F_x(e^{-t})=e^{-|t|}x^T D_+x\) and likewise for \(R_+\), defining their transported profiles as in GRH46. At \(\sigma=3/4\) the two-sided transform multiplies both forms by \(32/[15\zeta(3/2)]\). The ratio and the strictness margin are unchanged. For \(D_+=[1],R_+=[-1]\), both profiles satisfy the stated hypotheses and the positive margin is zero. Thus the two exact identities alone cannot force contraction. Other native test families require their own two-sided decay and a scale-normalized lower bound on the split block. [GRH46 source](https://drive.google.com/file/d/1_LVAOzG4AWLPsAHwDPFDk2bjocu__9LA/view) · [Run 24 quadratic form source](https://drive.google.com/file/d/11uquttuaHJvJN-hcQ0yqnLBZO1Oy2tpq/view)

For a concrete test form, restrict to the first dyadic interval \((D^2,2D^2]\) with weight \(1/p\), and the reversal-even sector on the four reduced mod-12 classes. In coordinates \(\{1,11\}\), \(\{5,7\}\) let \(D_+\) contain total mass and \(R_+\) contain signed character mass as diagonal entries. If \(S_i,I_i\) are the actual split and inert masses in a channel, the sharp relative margin on this space is \(\min_i 2\min(S_i,I_i)/(S_i+I_i)\). The check obtains these masses by a segmented prime sieve, the character by its full quadratic-residue table, and reciprocal enclosures by outward integer rounding. The mass in this dyadic subwindow is itself a lower certificate for the requested full window.

| \(D\) | Class number | \((L(1,\chi)/\pi)^2\) | Full-window \(h\) at least | Relative contraction at least in this test |
|---:|---:|---:|---:|---:|
| 163 | 1 | 1/163 | 0.032395 | 0.97651 |
| 907 | 3 | 9/907 | 0.024902 | 0.99398 |
| 2683 | 5 | 25/2683 | 0.021472 | 0.99864 |
| 5923 | 7 | 49/5923 | 0.019565 | 0.99889 |

These four negative prime discriminants have small class numbers relative to their size. The check enumerates reduced forms; the identification with \(L(1,\chi)\) uses the imaginary quadratic class number formula. No near-1 zero was measured. The finite lower bounds use independently computed physical prime mass. They are neither evidence for a common all-conductor lower bound of the listed size nor certification of the kernel's full whitened Weil matrix. The relative margin by itself is compatible with both channels having arbitrarily small total mass. [Class number formula](https://msp.org/ant/2026/20-6/ant-v20-n6-p.pdf#page=14)

## 5. A genuine but range-limited exceptional-character transfer to GAP-L1

Friedlander–Iwaniec's short-interval theorem concerns *every* endpoint in its stated range. With \(r=18290\), \(b=r^r\), conductor \(D\), \(x\ge D^r\), and \(x^{39/79}<y\le x\),
\[
 |\psi(x)-\psi(x-y)-y|\le C_{FI}\,yL(1,\chi)(\log x)^b
\]
for an absolute computable constant; no numerical value for that constant is assumed here. It gives a usable bound when the right side is a strict fraction of \(y\). [Authors' paper](https://doi.org/10.1007/s00029-004-0374-6) · [Friedlander's Theorem 2 with the explicit parameters](https://publications.mfo.de/bitstream/handle/mfo/2759/Report_03_12.pdf#page=11)

Use \(x=N^2+N, y=N\) for the lower half-shell; use \(x=N^2+2N,y=N\) for the upper half. For all sufficiently large \(N\) both pass the exponent test. If
\[
 D^r\le N^2+N,\qquad
 N^2+2N\le \exp\big((4C_{FI}L(1,\chi))^{-1/b}\big),
\]
each half-shell has \(\psi\)-mass at least \(3N/4\). At most one integer square belongs to either interval, and prime powers of exponent at least three up to \((N+1)^2\) carry \(O(N^{2/3}\log^2 N)\). Thus the full shell has \(\vartheta\)-mass at least \(3N/2-o(N)\). In this range the GAP-L1 receiver gives slack at least \(N\) eventually; the number of failing indices for this margin is zero. This conclusion applies equally to the distributed schedule wherever its single-shell remainder is uniformly \(o(N)\). It supersedes an exceptional-set count inside the specified window only. Outside it no improvement to Järviniemi's exponent \(7/50\) follows from this argument. [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11)

A generic exceptional zero does not guarantee a nonempty Friedlander–Iwaniec window. For \(\beta_0\) as above, elementary partial summation at \(D\) gives \(\sup_{1-1/\log D\le s\le1}|L'(s,\chi)|\ll(\log D)^2\), hence \(L(1,\chi)\ll (\log D)/\eta_z\). To see the derivative estimate, split the series at \(D\); use \(n^{1-s}\le e\) up to \(D\) and partial character sums bounded by \(D\) past it. Thus an exceptionally strong sufficient quality is \(\eta_z\gg(\log D)(r\log D)^b\), with a sufficiently large constant and headroom at both endpoints. No theorem here supplies such a zero, nor a sequence of windows covering all large \(N\).

## Replay and scope

Run `python character_checks.py` to reproduce `character_receipt.json`. Exact formal prime-log coefficient comparison tests the twisted projection both with disjoint and shared conductor heads. The receipt tabulates both moments and explicit Q3 witnesses by physical species. Enumeration tests the full three-rank rough carrier at \(D=4,7\), and the four conductor Gram tests use only the stated first dyadic windows. The numerical weights are rational enclosures and all sign comparisons use integer arithmetic. The new arguments are mathematical derivations and finite certificates. No Lean files were authored or rebuilt.

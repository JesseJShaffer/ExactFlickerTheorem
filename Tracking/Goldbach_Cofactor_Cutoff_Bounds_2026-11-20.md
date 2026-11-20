# How far to screen the lower Pven owners

For the Step 4B window from just above the cube root to the midpoint, Lean identifies the exact loss in the MUR cofactor margin. Two analytic deductions concern this particular certificate. A sufficiently small fixed power cutoff eventually gives a negative margin at **every** even target. A fixed power sufficiently close to the square root gives a positive margin at **almost every** even target. The analytic arguments below are on paper. The finite identities are kernel-checked. [Lean module](../Goldbach/Research/CofactorScreenMargin.lean)

## The finite identity

Let $E$ be a large even integer, $B=E/2$, $z=\lceil E^{1/3}\rceil$, and $L=z+1$. Admit lower coordinates $a\in[L,B]$ with both $a$ and $E-a$ coprime to 6. Write $P(E)$ for the number of admitted lower primes whose upper mirror has least prime factor greater than $z$. Write $G(E)$ for the number of pairs with both endpoints prime on this clip, counting the midpoint once. Let $C_s(E)$ count prime products $dk$, with $z<d\le k$ and $E-B\le dk\le E-L$, whose reflected lower coordinate $a=E-dk$ is admitted and either prime or has least factor greater than $s$. The test needs only the primes through $s$, provided it retains each prime's own seed. For example at $E=214$, the lower prime 11 must remain when screening through 11 because its upper mirror is $203=7\cdot29$.

Put $F_s=P-C_s$. Each composite upper mirror clearing $z$ has exactly two prime factors counting multiplicity, with its smaller factor the unique owner. The terms with a prime lower endpoint and a composite upper endpoint therefore cancel. Writing $D_s(E)$ for the number of admitted slots where **both** endpoints are composite, the lower least factor exceeds $s$ and the upper least factor exceeds $z$, gives

$$ F_s(E)=G(E)-D_s(E). $$

Lean also identifies the lower screen with omission of precisely the composite Pven channels through $s$. Whenever $B<(s+1)^3$, every lower endpoint in $D_s$ is $rt$ for primes $s<r\le t$ with $r\le\sqrt B$. Consequently $D_s$ is bounded by summing the counts of primes $r\le t\le B/r$ with the mirror $E-rt$ clearing $z$. At $s=\lfloor\sqrt B\rfloor$ the loss is zero. Goldbach on this clip still requires proving the resulting count positive at the prescribed target. [Pven screen identity](../Goldbach/Research/CofactorScreenMargin.lean#L116) · [Signed identity](../Goldbach/Research/CofactorScreenMargin.lean#L133) · [Lower-owner bound](../Goldbach/Research/CofactorScreenMargin.lean#L168)

## Small cutoffs eventually fail at every target

There are absolute $\eta>0$ and $E_0$ such that $F_s(E)<0$ for every even $E\ge E_0$ and every $s\le E^\eta$. This includes every fixed wheel and every cutoff $s=E^{o(1)}$ in this certificate. Other clips and other placement tests have their own margins.

Write $J(E)=\prod_{\ell\mid E,\ \ell>2}(\ell-1)/(\ell-2)$ over primes, and $J_{\le v}$ for the partial product through $v$. First, $P(E)\le C J(E)E/\log^2 E$ with an absolute $C$. In fact the forms $a,E-a$ must both avoid all primes through $v=E^\delta$ for a sufficiently small fixed $\delta>0$. The number of forbidden residues is one for $\ell\mid E$ and two otherwise. Counting residue classes through a squarefree modulus $m$ introduces error $O(2^{\omega(m)})$, whose sum through $D=E^{1/3}$ is $O(D\log D)$. The dimension-two upper sieve applies uniformly since the local counts at odd primes are at most two. Its density product is comparable to $J_{\le v}(E)/\log^2 v$ by Mertens' product formula and convergence of $\prod_{\ell>2}(1-1/(\ell-1)^2)$ to a positive constant. The same reasoning bounds the number of $t\le K$ for which $t,E-rt$ both avoid all primes through $K^\delta$, by $O(J(E)K/\log^2 K)$ whenever $r$ is a prime greater than $K^\delta$. In that case multiplication by $r$ is invertible at every sieving prime. [Tao, fundamental lemma and two-form application](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

For the opposite estimate, choose a prime $E^{3/8}<d\le E^{5/12}$ and put $K=E/d$. Take primes $5K/8<k\le3K/4$, so that $z<d<k$ and $a=E-dk$ lies in $[E/4,3E/8)$. For $(\log E)^2\le y\le E^{\eta_0}$, with $\eta_0$ a sufficiently small absolute constant, sieve out $k$ for which $\ell\mid a$ at a prime $\ell\le y$. Once $k$ is prime its size, and the size of $d$, make this exclusion automatic at $\ell\mid E$. For each remaining $\ell$ there is one forbidden reduced residue $k\equiv E d^{-1}\pmod\ell$. Clearing through $y$ also guarantees that $a$ is on the required rail, since $dk$ is coprime to 6.

Use von Mangoldt weights in the $k$ interval. For squarefree products $m$ of the sieving primes the main term for the forbidden class is $K/(8\varphi(m))$. Bombieri–Vinogradov applied at the two endpoints bounds the sum of absolute remainders through $K^{1/4}$ by $O_A(K/\log^A K)$ for every fixed $A$. The residue-class maximum gives uniformity in $d,E$. In the formulation centered at the mean over reduced residues, the prime number theorem and $\sum_{m\le D}1/\varphi(m)\ll\log D$ allow the same main term. The dimension-one sieve product is comparable to $J_{\le y}(E)/\log y$ by the same Euler factors. Moreover $\log(J(E)/J_{\le y}(E))\ll\log E/(y\log y)$, since at most $\log E/\log y$ prime divisors of $E$ exceed $y$. Thus the product is comparable to $J(E)/\log y$ uniformly in this range. [Tao, Bombieri–Vinogradov, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)

Here $\log(K^{1/4})/\log y\ge7/(48\eta_0)$. Choose $\eta_0$ small enough that the lower sieve returns at least half its main term before the additive remainder. Removing proper prime powers costs $O(\sqrt K\log^2 K)$ in weight. Dividing by $\log K$ then leaves $\gg J(E)K/(\log K\log y)$ eligible primes $k$. Distinct smaller factors $d$ yield distinct products. The reciprocal sum over these primes $d$ tends to $\log(10/9)>0$, so $C_y(E)\ge cJ(E)E/(\log E\log y)$ for an absolute $c>0$. Set $y=E^\eta$ for $0<\eta<\min(\eta_0,c/(2C))$. The lower bound exceeds the entire screened supply, and decreasing $s$ can only increase the cap. Integer cutoffs give the same prime tests as their real counterparts. [Tao, lower-bound fundamental lemma, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## A cutoff below the square root works at almost every target

Take $s=\lfloor E^{1/2-\varepsilon}\rfloor$ with $0<\varepsilon\le1/12$. Then $B<(s+1)^3$. For each possible lower owner $s<r\le\sqrt B$, put $K=E/r$. The cofactor $t\ge r$ is prime and the mirror $E-rt$ clears $z$. Both avoid every prime through $K^\delta$, since $K^\delta<\min(r,z)$ for the small absolute $\delta$ above. Summing the two-form upper bound over $r$ and using $\log K\asymp\log E$ gives, at every sufficiently large even target,

$$ 0\le G(E)-F_s(E)\le C'\bigl(\varepsilon+1/\log E\bigr)J(E)\,E/\log^2 E. $$

Indeed, the reciprocal sum over these prime owners is at most $\log((1/2)/(1/2-\varepsilon))+O(1/\log E)$ by the prime reciprocal sum estimate. This is $O(\varepsilon+1/\log E)$ uniformly over the stated range. If $s\ge\lfloor\sqrt B\rfloor$, the loss vanishes directly.

For the almost-all conclusion, let $R_2(E)$ be the ordered prime-pair count weighted by $\log p\log q$. Its classical mean-square approximation by $E\mathfrak S(E)$ has squared error sum $O_A(X^3/\log^A X)$ on $[X,2X]$, for every fixed $A>0$. For even $E$, $\mathfrak S(E)=2C_2J(E)$ where $C_2>0$ is the twin-prime product. Chebyshev's inequality therefore gives $R_2(E)\ge C_2 J(E) E$ outside $O_A(X/\log^A X)$ even targets. Divide by $\log^2 E$ to bound the ordered unweighted count below, omit at most $2z$ ordered pairs with a small endpoint, then halve to get $G(E)\ge b J(E)E/\log^2E$ for some absolute $b>0$. Endpoints above $z$ already obey the rail test. Fix $\varepsilon<\min(1/12,b/(4C'))$. Subtracting the pointwise loss bound proves $F_s(E)\gg J(E)E/\log^2E$ off the same exceptional set. These arguments give an existential choice of exponent. They leave positivity at each exceptional residual midpoint open. [Zaccagnini, equations (2.1), (2.11) and Theorem 4.1](https://people.dmi.unipr.it/alessandro.zaccagnini/psfiles/didattica/circle.pdf)

## Finite check at a residual target

At $E=8{,}388{,}608$ the window has $z=204$, $B=4{,}194{,}304$, screened prime supply 40,846 and 24,923 actual prime pairs. Two independent counts give the following margins. [Cofactor enumeration](Build_Audits/audit_goldbach_offset_cofactors.py)

| Lower owner cutoff | Charged upper products | Signed margin | Surviving composite–composite slots |
| ---: | ---: | ---: | ---: |
| 3 | 85,295 | −44,449 | 69,372 |
| 13 | 43,955 | −3,109 | 28,032 |
| 17 | 41,244 | −398 | 25,321 |
| 204 | 23,569 | 17,277 | 7,646 |
| 646 | 18,803 | 22,043 | 2,880 |
| 2,048 | 15,923 | 24,923 | 0 |

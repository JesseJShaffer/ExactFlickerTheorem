# 5UP / MUR / FiberSpace — Deterministic Exclusion Discrepancy

## 1. The central mathematical advancement

Deterministic Exclusion Discrepancy converts the observed behavior of Flicker into exact arithmetic statements about how many candidate positions survive modular obstructions within a finite physical interval.

It connects five established parts of the research:

1. Factorial/primorial Lighthouse anchors and modular Rays.
2. CRT exclusion geometry and finite PrefixMask counting.
3. C4 SignedQR, Shear, and inverse-phase arithmetic.
4. C2b/C3b first-owner masks and exact finite queries.
5. Signed Flicker, Twin-Flicker T5, and Track C capacity accounting.

The fundamental relationship is

\\[ \boxed{ \text{Actual surviving population} = \text{Complete-period main term} + \text{Exact finite-prefix discrepancy}. } \\]

More explicitly, for a finite modular exclusion system,

\\[ \boxed{ C(n)=n\rho+\varepsilon(n). } \\]

Here:

- \\(C(n)\\) is the exact number of surviving positions in an interval of length \\(n\\).
- \\(\rho\\) is the exact fraction of admissible positions in a complete modular period.
- \\(\varepsilon(n)\\) is the signed discrepancy caused by the interval's starting phase and its partial period.

All three quantities are precisely defined. The main term and discrepancy are rational numbers, while \\(C(n)\\) is an integer.

The central objective is to derive a deterministic upper bound on the obstruction discrepancy strong enough to guarantee that a physically admissible survivor remains after all relevant proper-owner stages.

### Mathematical status

| Component                                  | Status                                                 |
| ------------------------------------------ | ------------------------------------------------------ |
| CRT complete-period population             | Universal arithmetic theorem                           |
| Exact finite-prefix decomposition          | Universal arithmetic theorem                           |
| Inclusion–exclusion discrepancy bound      | Universal theorem, with a direct proof below           |
| External-prime collision and resonance     | Universal arithmetic theorem                           |
| Stagewise integer discrepancy recurrence   | Universal identity; T5 specialization compiled in Lean |
| C3b finite-prefix owner queries            | Kernel-accepted                                        |
| C4 signed Shear/QR coordinates             | Kernel-accepted                                        |
| Periodic Exclusion Capacity V1             | Finite-exact experiment                                |
| Sharper owner-aware capacity bound         | Active theorem-development target                      |
| Global strict Goldbach/Twin Prime capacity | Project closure target                                 |

The distinction between the last two rows is useful: the machinery already gives exact finite counts and general-purpose bounds, while the closure research seeks a bound whose strength is sufficient for every relevant physical target.

## 2. From empirical Flicker to exact discrepancy

The Flicker experiments found that modular and owner-state populations can undergo large position-by-position changes while their aggregate counts vary much less.

For example, the hardened \\(N=11\\) OMC experiment measured more than 7.7 million changing owner states between adjacent Wave segments, while the net composite-owner population changed by 63,394.

This led to an important mathematical question:

Can the small aggregate change be explained and bounded by exact modular phase arithmetic?

The initial statistical approach measured normalized occupancy variation, resonance-adjusted standard deviations, and support/depth scaling.

The deterministic approach instead studies the finite set itself.

Let

\\[ I_n=\\{0,1,\ldots,n-1\\}. \\]

For each prime modulus \\(q\\), let \\(F_q\\) be its forbidden residue classes.

Define the surviving set

\\[ \boxed{ S_Q(n)= \\{k\in I_n: k\bmod q\notin F_q \text{ for every }q\in Q\\}. } \\]

The exact survivor count is

\\[ \boxed{C_Q(n)=|S_Q(n)|.} \\]

This is a set-theoretic quantity. CRT and integer division supply its arithmetic calculation.

The conversion from Flicker to deterministic discrepancy is therefore

\\[ \boxed{ \text{Observed occupancy variation} \longrightarrow \text{exact finite-set cardinality} \longrightarrow \text{arithmetic discrepancy bound}. } \\]

## 3. The external-prime modular rules

Let

\\[ W=P^\\#, \qquad B=\Gamma W, \\]

where \\(\Gamma\\) is \\(P\\)-smooth: every prime factor of \\(\Gamma\\) is at most \\(P\\).

Let \\(q>P\\) be prime.

Then

\\[ \boxed{\gcd(q,W)=1,\qquad\gcd(q,\Gamma)=1.} \\]

These two invertibility conditions are fundamental to the smooth-depth Flicker model.

Write a base position as

\\[ \boxed{x(k)=kW+r.} \\]

We study two configurations.

### 3.1 Direct configuration

The direct pair is

\\[ \boxed{ x(k),\qquad x(k)+XB. } \\]

The first endpoint is divisible by \\(q\\) when

\\[ kW+r\equiv0\pmod q, \\]

hence

\\[ \boxed{ k\equiv-rW^{-1}\pmod q. } \\]

The second endpoint is divisible by \\(q\\) when

\\[ (k+X\Gamma)W+r\equiv0\pmod q, \\]

hence

\\[ \boxed{ k\equiv-rW^{-1}-X\Gamma\pmod q. } \\]

The difference between the forbidden cell phases is

\\[ \boxed{X\Gamma\bmod q.} \\]

Since \\(\Gamma\\) is invertible modulo \\(q\\), the two forbidden classes coincide exactly when

\\[ \boxed{q\mid X.} \\]

### 3.2 Reverse configuration

The reverse complementary pair is

\\[ \boxed{ x(k),\qquad XB-x(k). } \\]

Its forbidden residues are determined by

\\[ kW+r\equiv0\pmod q \\]

and

\\[ XB-kW-r\equiv0\pmod q. \\]

Thus

\\[ \boxed{ k\equiv-rW^{-1}\pmod q } \\]

or

\\[ \boxed{ k\equiv X\Gamma-rW^{-1}\pmod q. } \\]

Again, the two classes coincide precisely when \\(q\mid X\\).

The direct and reverse systems therefore have the same local admissible cardinality.

### 3.3 Local cardinality theorem

Define

\\[ f_q(X)= \begin{cases} 1,&q\mid X,\\\ 2,&q\nmid X. \end{cases} \\]

Then

\\[ \boxed{ \\#\operatorname{Allowed}\_q(X)=q-f_q(X). } \\]

Equivalently,

\\[ \boxed{ \\#\operatorname{Allowed}\_q(X)= \begin{cases} q-1,&q\mid X,\\\ q-2,&q\nmid X. \end{cases} } \\]

This theorem holds for every external odd prime \\(q>P\\), every \\(P\\)-smooth \\(\Gamma\\), and every integer multiplier \\(X\\), under the stated coordinate construction.

It is one of the central universal arithmetic results supporting the Flicker research.

## 4. CRT gives the exact complete-period population

Let

\\[ Q=\\{q_1,\ldots,q_s\\} \\]

be a finite collection of distinct external primes.

Define its complete modular period

\\[ \boxed{ L=\prod\_{q\in Q}q. } \\]

At each prime, there are \\(q-f_q\\) admissible classes.

The Chinese Remainder Theorem gives

\\[ \boxed{ D=\prod\_{q\in Q}(q-f_q) } \\]

admissible states in one complete period.

Therefore the exact periodic density is

\\[ \boxed{ \rho=\frac DL = \prod\_{q\in Q} \left(1-\frac{f_q}{q}\right). } \\]

For any complete period of length \\(L\\),

\\[ \boxed{C(L)=D.} \\]

For \\(h\\) complete periods,

\\[ \boxed{C(hL)=hD.} \\]

These are exact arithmetic identities, valid for every finite squarefree prime support.

### 4.1 General finite-prefix identity

For any length \\(n\\), apply Euclidean division:

\\[ \boxed{n=hL+r,\qquad0\le r\<L.} \\]

Then

\\[ \boxed{ C(n)=hD+C(r). } \\]

For a general starting position \\(s\\), the corresponding formula is

\\[ \boxed{ C(s,n)=hD+C(s,r), } \\]

where the final term uses the residue phase of the interval beginning at \\(s\\).

Thus a long interval can be counted through complete-period multiplication plus one finite remainder query.

### 4.2 The exact discrepancy

Define

\\[ \boxed{ \varepsilon(n)=C(n)-n\frac DL. } \\]

Substitute \\(n=hL+r\\):

\\[ \varepsilon(n) = hD+C(r)-(hL+r)\frac DL. \\]

The complete-period terms cancel:

\\[ \boxed{ \varepsilon(n)=C(r)-r\frac DL. } \\]

This is a particularly important theorem.

The full finite-prefix discrepancy is determined entirely by the remaining partial period.

The quotient \\(h\\) controls the number of complete cycles; the residual \\(r\\) determines the discrepancy.

This is exactly the kind of separation that the QR/Shear architecture was designed to represent.

### 4.3 Integer discrepancy numerator

For Lean and HPC arithmetic, define

\\[ \boxed{ \mathcal E(n)=LC(n)-Dn. } \\]

Then

\\[ \boxed{ \varepsilon(n)=\frac{\mathcal E(n)}L. } \\]

The computation uses integers exclusively.

Because complete periods cancel,

\\[ \boxed{ \mathcal E(hL+r)=LC(r)-Dr. } \\]

This is useful for proof certificates: one can verify the exact discrepancy through integer multiplication, subtraction, and finite cardinality.

## 5. Proving the universal inclusion–exclusion discrepancy bound

This is the key arithmetic theorem behind the original Periodic Exclusion Capacity Audit.

Let \\(Q\\) be a nonempty finite set of distinct primes. At each prime \\(q\\), take a forbidden residue set \\(F_q\\) containing \\(f_q\\) distinct residues.

Define the indicator

\\[ b_q(k)= \sum\_{a\in F_q} \mathbf1\_{\\{k\equiv a\pmod q\\}}. \\]

Since the classes in \\(F_q\\) are distinct,

\\[ b_q(k)\in\\{0,1\\}. \\]

The allowed-position indicator is

\\[ \boxed{ g(k)=\prod\_{q\in Q}(1-b_q(k)). } \\]

Therefore the exact finite-prefix count is

\\[ \boxed{ C(n)=\sum\_{k=0}^{n-1}g(k). } \\]

### 5.1 Expand by inclusion–exclusion

Expanding the finite product gives terms indexed by subsets \\(T\subseteq Q\\).

For every selected prime \\(q\in T\\), choose one forbidden residue \\(a_q\in F_q\\).

The simultaneous conditions are

\\[ k\equiv a_q\pmod q \qquad(q\in T). \\]

CRT combines these into one progression

\\[ \boxed{ k\equiv a_T\pmod{m_T}, \qquad m_T=\prod\_{q\in T}q. } \\]

Thus each inclusion–exclusion term is the count of one arithmetic progression in a bounded interval.

### 5.2 Exact progression-counting formula

For integers \\(s,n\ge0\\), modulus \\(m>0\\), and canonical residue \\(0\le a\<m\\), define

\\[ N\_{m,a}(s,n) = \\#\\{k:s\le k\<s+n,\ k\equiv a\pmod m\\}. \\]

Its exact count is

\\[ \boxed{ N\_{m,a}(s,n)= \left\lfloor\frac{s+n-1-a}{m}\right\rfloor - \left\lfloor\frac{s-1-a}{m}\right\rfloor. } \\]

For every such progression,

\\[ \boxed{ \left| N\_{m,a}(s,n)-\frac nm \right|<1. } \\]

This last inequality follows directly from the difference between two floors.

It holds for every interval start \\(s\\), every interval length \\(n\\), and every positive modulus.

### 5.3 Count the inclusion–exclusion terms

For a subset \\(T\\), the number of forbidden-residue selections is

\\[ \prod\_{q\in T}f_q. \\]

Summing over all nonempty subsets gives

\\[ \sum\_{\varnothing\ne T\subseteq Q} \prod\_{q\in T}f_q = \boxed{ \prod\_{q\in Q}(1+f_q)-1. } \\]

Each corresponding progression has discrepancy less than one.

Applying the triangle inequality yields

\\[ \boxed{ \left| C(s,n)-n\rho \right| < U_Q, } \\]

where

\\[ \boxed{ \rho=\prod\_{q\in Q}\frac{q-f_q}{q}, \qquad U_Q=\prod\_{q\in Q}(1+f_q)-1. } \\]

This is the universal finite-prefix exclusion-discrepancy theorem.

Its proof consists entirely of finite-set inclusion–exclusion, CRT, Euclidean division, and integer inequalities.

### 5.4 The integer form

Recall

\\[ L=\prod q,\qquad D=\prod(q-f_q). \\]

Multiplying the inequality by \\(L\\),

\\[ \boxed{ |LC(s,n)-Dn|\<LU_Q. } \\]

Since all quantities inside the absolute value are integers, we also have

\\[ \boxed{ |LC(s,n)-Dn|\le LU_Q-1. } \\]

This is particularly suitable for Lean's integer arithmetic and for compact HPC proof certificates.

### 5.5 The survivor-capacity theorem

From

\\[ C(s,n)>n\rho-U_Q, \\]

we obtain the sufficient condition

\\[ \boxed{ n\rho>U_Q \quad\Longrightarrow\quad C(s,n)>0. } \\]

The implication applies to every starting phase \\(s\\).

An integer lower bound is

\\[ \boxed{ C(s,n)\ge \left\lfloor n\rho-U_Q\right\rfloor+1. } \\]

This provides an exact arithmetic solution for the indicated finite family of exclusion moduli whenever the sufficient inequality holds.

It can be applied to arbitrarily large interval locations and lengths.

## 6. Worked numerical example: two external primes

Consider a smooth-depth anchor with

\\[ P=3,\quad W=2\cdot3=6,\quad\Gamma=32,\quad B=192. \\]

Choose the wheel residue

\\[ r=1. \\]

The cell coordinate is

\\[ x(k)=6k+1,\qquad0\le k<32. \\]

Take the external prime set

\\[ Q=\\{5,7\\}. \\]

We will compare the ordinary multiplier \\(X=1\\) with the resonant multiplier \\(X=5\\).

### 6.1 Direct pair with \\(X=1\\)

The pair is

\\[ \boxed{ 6k+1,\qquad6k+193. } \\]

Modulo 5, the forbidden cell classes are

\\[ \boxed{k\equiv2,4\pmod5.} \\]

Modulo 7, they are

\\[ \boxed{k\equiv1,4\pmod7.} \\]

Thus

\\[ f_5=f_7=2. \\]

The complete period is

\\[ L=5\cdot7=35. \\]

The full-period admissible count is

\\[ D=(5-2)(7-2)=15. \\]

So

\\[ \boxed{\rho=\frac{15}{35}=\frac37.} \\]

For the 32-cell interval, the exact allowed indices are

\\[ \boxed{ \begin{aligned} S=\\{& 0,3,5,6,10,13,16,20,\\\ &21,23,26,28,30,31 \\}. \end{aligned} } \\]

There are exactly

\\[ \boxed{C(32)=14} \\]

survivors under these two external-prime tests.

The complete-period main term is

\\[ 32\cdot\frac37=\frac{96}{7}. \\]

The exact discrepancy is

\\[ \boxed{ \varepsilon(32) = 14-\frac{96}{7} = \frac27. } \\]

The integer discrepancy numerator is

\\[ \boxed{ \mathcal E(32) = 35(14)-15(32)=10. } \\]

The universal inclusion–exclusion error allowance is

\\[ U_Q=(1+2)(1+2)-1=8. \\]

So the observed error is much smaller:

\\[ \boxed{ |\varepsilon(32)|=\frac27<8. } \\]

In fact, across every prefix from length 1 through 32 in this example, the largest absolute discrepancy is \\(11/7\\).

### 6.2 Direct pair with resonance \\(X=5\\)

Now consider

\\[ \boxed{ 6k+1,\qquad6k+961. } \\]

At modulus 5, the two forbidden classes coincide because \\(5\mid X\\).

The single forbidden class is

\\[ \boxed{k\equiv4\pmod5.} \\]

At modulus 7, the two forbidden classes are

\\[ \boxed{k\equiv1,2\pmod7.} \\]

Consequently,

\\[ f_5=1,\qquad f_7=2. \\]

The complete-period count increases to

\\[ D=(5-1)(7-2)=20. \\]

Thus

\\[ \boxed{\rho=\frac{20}{35}=\frac47.} \\]

The exact 32-cell survivor count is

\\[ \boxed{C(32)=18.} \\]

The discrepancy is

\\[ \boxed{ \varepsilon(32) = 18-32\cdot\frac47 =-\frac27. } \\]

And the integer numerator is

\\[ \boxed{\mathcal E(32)=-10.} \\]

The universal error allowance improves to

\\[ U_Q=(1+1)(1+2)-1=5. \\]

### 6.3 Comparing the two cases

| Quantity                         | \\(X=1\\)  | \\(X=5\\)  |
| -------------------------------- | ---------- | ---------- |
| Forbidden classes modulo 5       | 2          | 1          |
| Forbidden classes modulo 7       | 2          | 2          |
| Complete-period capacity \\(D\\) | 15         | 20         |
| Exact 32-cell survivors          | 14         | 18         |
| Exact discrepancy                | \\(+2/7\\) | \\(-2/7\\) |
| Universal IE allowance           | 8          | 5          |

This example demonstrates three independent arithmetic effects.

The CRT main term increases under resonance. The actual finite-prefix count increases as well. The signed finite-prefix discrepancy can have either sign, with the precise value determined by the interval phase.

The reverse complementary orientation gives the same complete-period capacities and, for these selected 32-cell examples, the same survivor counts: 14 and 18. Its actual surviving indices differ, illustrating direct/reverse cardinality duality alongside distinct physical arrangements.

## 7. A stronger exact result from the five-prime test

Consider the first five external primes above support \\(P=7\\):

\\[ \boxed{ Q=\\{11,13,17,19,23\\}. } \\]

In the generic two-forbidden-class case,

\\[ f_q=2 \\]

for every prime.

The full period is

\\[ \boxed{ L=11\cdot13\cdot17\cdot19\cdot23 =1,062,347. } \\]

The admissible complete-period population is

\\[ \boxed{ D=9\cdot11\cdot15\cdot17\cdot21 =530,145. } \\]

Therefore

\\[ \boxed{ \rho=\frac{530145}{1062347} \approx0.49903186. } \\]

The generic IE error allowance is

\\[ \boxed{ U_Q=3^5-1=242. } \\]

The positivity criterion is

\\[ n\frac{530145}{1062347}>242. \\]

Solving this exact integer inequality gives

\\[ \boxed{n\ge485.} \\]

At \\(n=485\\),

\\[ 485(530145)-242(1062347)=32351>0. \\]

Therefore:

> Five-prime deterministic capacity theorem.\
> For any choice of two forbidden residue classes at each prime in \\(\\{11,13,17,19,23\\}\\), every interval of at least 485 consecutive cell indices contains an admissible index.

This is a universal consequence of the proven inclusion–exclusion bound.

It applies to every placement of the forbidden residues and every interval starting position.

For the direct/reverse Flicker geometry, resonance replaces some two-class restrictions with one-class restrictions, increasing the complete-period admissible population and reducing the generic IE allowance. Hence the same 485-cell guarantee applies to those collision configurations.

This is an arithmetic theorem valid over infinitely many interval locations.

The complete proper-prime sieve is obtained by extending the exclusion system to its full eligible prime horizon. The five-prime theorem supplies a reusable certified capacity component within that larger calculation.

### 7.1 Relationship to the V1 experimental results

The Periodic Exclusion Capacity V1 audit tested depths including 128 and 512.

For the five-prime set above:

- At \\(n=128\\), exact queries can certify survivor counts while the generic phase-independent estimate leaves a wider error allowance.
- At \\(n=512\\), the universal inequality itself certifies positivity for every phase.

The exact threshold \\(485\\) explains the observed transition.

This is a particularly useful example of empirical research leading directly to a universal arithmetic theorem.

## 8. Stronger bounds through the exact PrefixMask remainder

The inclusion–exclusion bound is independent of the actual positions of the forbidden classes.

This is useful for universal estimates, but the accepted C3b finite-prefix architecture can retain much more information.

The sharper approach is to use the actual periodic bitmap.

Let \\(g(k)\in\\{0,1\\}\\) be the allowed-state indicator with period \\(L\\).

Define its rank function over one complete period:

\\[ \boxed{ R(t)=\sum\_{k=0}^{t-1}g(k), \qquad0\le t\le L. } \\]

Then

\\[ R(0)=0,\qquad R(L)=D. \\]

### 8.1 Exact counting for a shifted window

Let a finite interval begin at integer \\(s\\) and have length \\(n\\).

Set

\\[ s_0=s\bmod L,\qquad n=hL+r,\qquad0\le r\<L. \\]

The exact count is

\\[ \boxed{ C(s,n)=hD+ \begin{cases} R(s_0+r)-R(s_0), &s_0+r\le L,\\\\[2mm] D-R(s_0)+R(s_0+r-L), &s_0+r>L. \end{cases} } \\]

This is a universal finite-period counting identity.

The calculation requires only the quotient/remainder coordinates and a small number of rank lookups once the period index is available.

### 8.2 The exact phase-specific discrepancy

Define

\\[ \boxed{ \Delta_Q(s,n) = C(s,n)-n\frac DL. } \\]

Because full periods contribute their exact expected count,

\\[ \boxed{ \Delta_Q(s,hL+r) = C(s,r)-r\frac DL. } \\]

Thus the sharp finite-prefix discrepancy is a function of the interval's phase and remaining period length.

For a fixed starting phase \\(s\\), define

\\[ \boxed{ D_Q(s) = \max\_{0\le r\<L} \left|C(s,r)-r\frac DL\right|. } \\]

A universal phase-independent sharp bound is

\\[ \boxed{ D_Q^\* = \max\_{\substack{0\le s\<L\\\0\le r\<L}} \left|C(s,r)-r\frac DL\right|. } \\]

Both maxima are finite exact arithmetic objects.

They can be evaluated using the periodic rank index and represented with integer discrepancy numerators.

This gives an immediate stronger theorem:

\\[ \boxed{ |C(s,n)-n\rho|\le D_Q^\*. } \\]

The proof is direct from periodicity and the definition of the maximum.

### 8.3 Sharp survivor positivity

The corresponding sufficient criterion is

\\[ \boxed{ n\rho>D_Q^\* \quad\Longrightarrow\quad C(s,n)>0 } \\]

for every starting phase.

Even more precisely, define the minimum exact interval population

\\[ \boxed{ K_Q(n)=\min\_{0\le s\<L}C(s,n). } \\]

Then

\\[ \boxed{ K_Q(n)>0 } \\]

is an exact necessary and sufficient condition for every length-\\(n\\) interval to contain an allowed position.

This is the exact finite-set capacity theorem for the selected modular exclusion system.

Its proof is a finite minimum over the CRT period.

### 8.4 A further exact rule: maximal admissible gap

There is an especially useful set-theoretic formulation.

Suppose the allowed positions in one complete period are

\\[ 0\le a_1\<a_2<\cdots\<a_D\<L. \\]

Define the cyclic gaps

\\[ g_i=a\_{i+1}-a_i\qquad(i\<D) \\]

and

\\[ g_D=L+a_1-a_D. \\]

Let

\\[ \boxed{G_Q=\max_i g_i.} \\]

Then every interval of \\(G_Q\\) consecutive integers contains an admissible position.

Furthermore, \\(G_Q\\) is the smallest positive integer with that universal interval guarantee.

This follows from the arrangement of the allowed residues around the complete CRT cycle.

This is a particularly strong result because it replaces a generic discrepancy estimate with an exact maximal-gap certificate.

For the worked \\(Q=\\{5,7\\}\\) direct example, both multipliers \\(X=1\\) and \\(X=5\\) have maximum cyclic admissible gap

\\[ \boxed{G_Q=4.} \\]

Therefore every four consecutive cell indices contain at least one survivor under the corresponding two-prime mask.

That conclusion holds across infinitely many repeated CRT periods.

The accepted finite-prefix query architecture offers a natural route to computing and certifying these exact gap bounds for larger owner-aware masks.

## 9. Stagewise discrepancy: the incremental arithmetic solution

The next improvement is to update the discrepancy one prime stage at a time.

Suppose the current sieve state has:

\\[ L=\text{period}, \\]

\\[ D=\text{admissible positions per period}, \\]

\\[ C=\text{survivors in the current finite interval}, \\]

and

\\[ \mathcal E=LC-Dn. \\]

Insert a new external prime \\(q\\) with \\(f\\) forbidden residue classes.

Let \\(m_q\\) be the number of currently surviving finite positions removed at this new stage.

Then

\\[ \boxed{ C'=C-m_q. } \\]

The new period and full-period cardinality are

\\[ \boxed{ L'=qL,\qquad D'=(q-f)D. } \\]

Therefore

\\[ \mathcal E' =qL(C-m_q)-(q-f)Dn. \\]

Rearranging gives

\\[ \boxed{ \mathcal E'=(q-f)\mathcal E+LJ_q, } \\]

where

\\[ \boxed{ J_q=fC-qm_q. } \\]

This is a universal integer identity for the indicated finite-stage counting system.

It is especially useful because the entire update depends on the previous exact state and the newly removed population.

### 9.1 Worked stagewise example

Return to the earlier 32-cell direct example.

For \\(X=1\\), the exact stages are:

| Stage            | New forbidden classes \\(f\\) | Newly removed \\(m_q\\) | Survivors \\(C\\) | Period \\(L\\) | Full-period count \\(D\\) | Discrepancy numerator \\(\mathcal E\\) |
| ---------------- | ----------------------------- | ----------------------- | ----------------- | -------------- | ------------------------- | -------------------------------------- |
| Initial          | —                             | —                       | 32                | 1              | 1                         | 0                                      |
| Insert \\(q=5\\) | 2                             | 12                      | 20                | 5              | 3                         | 4                                      |
| Insert \\(q=7\\) | 2                             | 6                       | 14                | 35             | 15                        | 10                                     |

At the first stage,

\\[ J_5=2(32)-5(12)=4. \\]

Thus

\\[ \mathcal E_5=3(0)+1(4)=4. \\]

At the second stage,

\\[ J_7=2(20)-7(6)=-2. \\]

Therefore

\\[ \mathcal E_7=5(4)+5(-2)=10. \\]

This exactly reproduces the previously calculated final discrepancy.

For resonant \\(X=5\\), the stages become:

| Stage            | \\(f\\) | \\(m_q\\) | Survivors \\(C\\) | Period \\(L\\) | Full-period count \\(D\\) | \\(\mathcal E\\) |
| ---------------- | ------- | --------- | ----------------- | -------------- | ------------------------- | ---------------- |
| Initial          | —       | —         | 32                | 1              | 1                         | 0                |
| Insert \\(q=5\\) | 1       | 6         | 26                | 5              | 4                         | 2                |
| Insert \\(q=7\\) | 2       | 8         | 18                | 35             | 20                        | −10              |

Again the recurrence gives the exact final answer.

This is the practical arithmetic advantage of the incremental approach: each new prime stage contributes a separately measurable integer correction.

## 10. Relationship to the compiled Twin-Flicker T5 recurrence

The Twin-Flicker T5 work already has a compiled integer recurrence in its cofactor normalization.

Its local discrepancy is

\\[ \boxed{ J\_\ell=C\_{\mathrm{before}}-(\ell-1)M\_\ell. } \\]

Its cumulative recurrence is

\\[ \boxed{ \mathcal E\_{\mathrm{new}} = (\ell-2)\mathcal E\_{\mathrm{old}} + B\_{\mathrm{old}}J\_\ell. } \\]

The generic finite-prefix recurrence derived above is

\\[ \boxed{ \mathcal E'=(q-f)\mathcal E+L(fC-qm_q). } \\]

They share the same structural form:

\\[ \boxed{ \text{new signed discrepancy} = \text{scaled previous discrepancy} + \text{new local correction}. } \\]

The generic formula measures removal of finite candidate positions under a new residue-class stage. The T5 formula uses its specific cofactor population, occupied-residue definition, and normalization.

The adapter theorem between these counting conventions is a valuable next Lean target.

Once the objects \\(C\_{\mathrm{before}},M\_\ell,B\_{\mathrm{old}}\\) are connected to the C3b first-owner query counts, the existing recurrence can serve as a proof-facing incremental capacity engine.

## 11. First-owner exclusion: the set-theoretic refinement

Raw modular obstruction sets can overlap.

To calculate physical obstruction capacity, the project assigns each blocked candidate to its first eligible proper owner.

Let the external primes be ordered:

\\[ q_1\<q_2<\cdots\<q_s. \\]

Let \\(B\_{q_i}\\) be the proper obstruction set at stage \\(q_i\\).

Define the first-owner sets recursively:

\\[ \boxed{ O\_{q_i} = B\_{q_i} \setminus \bigcup\_{j\<i}B\_{q_j}. } \\]

The owner sets are pairwise disjoint.

Their union equals the complete proper obstruction union:

\\[ \boxed{ \bigcup_iO\_{q_i} = \bigcup_iB\_{q_i}. } \\]

Consequently,

\\[ \boxed{ \left|\bigcup_iB\_{q_i}\right| = \sum_i|O\_{q_i}|. } \\]

For a finite candidate set \\(I\\), its survivor count is

\\[ \boxed{ |S| = |I|-\sum_i|O\_{q_i}|. } \\]

This is a universal finite-set theorem.

The appropriate arithmetic guard for a prime \\(q\\) properly obstructing a number \\(x\\) is

\\[ q\mid x,\qquad 1\<q\<x. \\]

When assigning \\(q\\) as the least prime factor of a composite, the associated square-frontier condition is

\\[ q^2\le x. \\]

For paired Goldbach states, endpoint-specific properness and minimum-owner ordering are incorporated into the mask definition.

### 11.1 The owner-aware stage recurrence

Let \\(S\_{i-1}\\) be the surviving candidate set before inserting prime \\(q_i\\).

Then

\\[ \boxed{ O\_{q_i}=S\_{i-1}\cap B\_{q_i} } \\]

and

\\[ \boxed{ S_i=S\_{i-1}\setminus O\_{q_i}. } \\]

Thus

\\[ \boxed{ |S_i|=|S\_{i-1}|-|O\_{q_i}|. } \\]

The generic discrepancy recurrence can use

\\[ m\_{q_i}=|O\_{q_i}| \\]

when its sieve domain and proper-owner filtration agree exactly.

This is the central bridge between CRT residue arithmetic and physical first-owner accounting.

### 11.2 Why this improves the capacity calculation

A raw prime stage may strike several candidates already assigned to earlier primes.

First-owner accounting separates the newly removed population from inherited obstruction incidence.

The exact arithmetic therefore becomes

\\[ \boxed{ \text{candidate capacity} - \text{unique owner mass} = \text{survivor capacity}. } \\]

This is the form needed for Track C, the upper-prime source budget, and the signed residual-slack framework.

## 12. How C3b and C4 support deterministic discrepancy

The accepted kernel already contains two important computational layers.

### 12.1 C4 SignedQR and Shear

The accepted C4 coordinate has the form

\\[ \boxed{ x=(j\Gamma+t)W+a. } \\]

It provides canonical signed quotient/residual representation, inverse phases, residual fibers, and segment transport.

For a coprime external modulus \\(q\\), the inverse-phase calculation can produce the forbidden cell residue directly.

A calculation can therefore move from a physical integer condition

\\[ q\mid x \\]

to a finite signed residue restriction on \\(t\\).

This is the arithmetic front end of the discrepancy engine.

### 12.2 C3b exact finite-prefix queries

The C3b layer provides the indexed counting infrastructure, including declarations such as

```
MURHPC.FiniteOwnerPrefix.prefixCount
MURHPC.FiniteOwnerPrefix.query
MURHPC.FiniteOwnerPrefix.segmentCount

MURHPC.PairedOwnerQueries.ownerBuildWithin
MURHPC.PairedOwnerQueries.sameOwnerBuildWithin
```

These support bounded signed windows, clipping, finite owner-query cardinality, and agreement with accepted physical row/radius/cofactor fibers.

The next discrepancy module can reuse these interfaces to calculate

\\[ C(s,n) \\]

and

\\[ LC(s,n)-Dn \\]

exactly.

### 12.3 Suggested formal theorem package

| Theorem or interface             | Mathematical content                   | Development role                 |
| -------------------------------- | -------------------------------------- | -------------------------------- |
| `externalPrime_unit_mod_support` | \\(q>P\Rightarrow\gcd(q,W)=1\\)        | Modular inverses                 |
| `smoothDepth_external_coprime`   | \\(P\\)-smooth \\(\Gamma\\), \\(q>P\\) | Depth-phase invertibility        |
| `cellIndex_strike_congruence`    | Divisibility iff one residue class     | Raw phase                        |
| `direct_collision_iff`           | Collision iff \\(q\mid X\\)            | Direct paired capacity           |
| `reverse_collision_iff`          | Collision iff \\(q\mid X\\)            | Reverse paired capacity          |
| `crt_allowed_card`               | \\(D=\prod(q-f_q)\\)                   | Complete-period capacity         |
| `periodic_prefix_count`          | Quotient/remainder count               | Exact finite intervals           |
| `exclusion_discrepancy_bound`    | Universal IE bound                     | Phase-independent certificate    |
| `prefix_rank_discrepancy`        | Exact remainder/rank error             | Sharp phase-specific certificate |
| `stage_discrepancy_recurrence`   | \\(\mathcal E'=a\mathcal E+LJ\\)       | Signed update                    |
| `owner_stage_cardinality`        | First-owner partition                  | Physical obstruction count       |
| `t5_stage_adapter`               | Cofactor \\(J\_\ell\\) to finite query | Twin-Flicker integration         |
| `capacity_margin_bridge`         | Exact survivor lower bound             | Track C integration              |

The arithmetic statements in the initial rows have direct universal proofs. The final adapter and capacity rows identify the remaining integration targets.

## 13. Applications beyond the original Flicker experiment

The same deterministic discrepancy mathematics has several broader uses.

### 13.1 Goldbach and twin-prime candidate counting

A paired candidate requires both endpoints to survive the selected prime restrictions.

CRT supplies the exact complete-period candidate population, and PrefixMask supplies the exact physical-window count.

First-owner accounting then classifies proper obstruction removals.

### 13.2 Semiprime and Exact Species populations

A composite species can be classified by least prime factor, greatest prime factor, factor depth, and square status.

The owner-aware finite-prefix counts can be refined by species:

\\[ \boxed{ |O_q| = \sum\_{\sigma} |O\_{q,\sigma}|, } \\]

where \\(\sigma\\) ranges over a disjoint Exact Species partition.

This permits semiprimes, prime squares, higher prime powers, mixed products, and other composite classes to contribute separately to the obstruction budget.

### 13.3 Sparse modular counting and arithmetic databases

A periodic residue mask can be stored once, while finite-window counts are answered by quotient/remainder arithmetic and rank lookups.

This is useful for modular database indexing, segmented sieves, exact arithmetic progression queries, and compressed storage of structured integer sets.

### 13.4 Parallel computation

For a partition into disjoint finite intervals \\(I_1,\ldots,I_s\\),

\\[ \boxed{ C(I)=\sum\_{j=1}^s C(I_j). } \\]

The corresponding discrepancy numerator also adds when each block is evaluated against the same fixed density:

\\[ \boxed{ \mathcal E(I) = \sum\_{j=1}^s\mathcal E(I_j). } \\]

Thus worker-local exact counts and signed errors can be merged deterministically.

### 13.5 Discrete modular topology

The CRT space

\\[ \prod\_{q\in Q}\mathbb Z/q\mathbb Z \\]

is a finite discrete modular state space.

The allowed set is a Cartesian product of local admissible states, and CRT identifies it with a periodic subset of \\(\mathbb Z/L\mathbb Z\\).

Translation by one advances through this finite cycle.

The discrepancy

\\[ C(s,n)-n\rho \\]

measures how the orbit's finite initial segment occupies that allowed subset relative to its complete-cycle density.

This provides a topological/dynamical interpretation of the same exact arithmetic calculation, and connects naturally with FiberSpace's modular-fiber representation.

## 14. What remains to develop for strict capacity

The strongest remaining research objective is to combine three types of exact information.

### 14.1 Stagewise phase discrepancy

Control the signed contribution of each inserted external prime:

\\[ \boxed{J_q=f_qC-qm_q.} \\]

For the T5 cofactor normalization, use its corresponding

\\[ \boxed{J\_\ell=C\_{\rm before}-(\ell-1)M\_\ell.} \\]

The positive contribution

\\[ J_q^+=\max(J_q,0) \\]

is especially relevant when estimating worst-case loss or capacity deficit.

### 14.2 First-owner competition

Use C2b/C3b to compute the additional owner mass after previous owner stages have been applied.

This gives exact intersection and overlap accounting for the physical candidates.

### 14.3 Square-frontier activation

A prime \\(q\\) first becomes a unique LPF composite owner at \\(q^2\\).

For a moving Wave or target interval, the stage budget therefore incorporates the new owner primes whose squares enter the physical domain.

The frontier width and owner-stage population can be treated separately from the periodic inherited-owner phase.

These three pieces support a proposed bound of the form

\\[ \boxed{ \text{total physical obstruction} \le \text{periodic owner main term} + \text{finite-prefix correction} + \text{frontier correction}. } \\]

The precise coefficients are supplied by the physical source-budget and owner-ledger definitions.

A sufficient closure condition is then

\\[ \boxed{ \text{candidate capacity} > \text{bounded total proper obstruction}. } \\]

The remaining task is to establish this strict comparison uniformly over the target range required by the Goldbach or Twin Prime carrier.

## 15. Mathematical results and their scopes

| Result                                        | Infinite or finite scope                                     | Status                       |
| --------------------------------------------- | ------------------------------------------------------------ | ---------------------------- |
| CRT product population                        | Every finite coprime modulus family                          | Universal theorem            |
| Complete-period density                       | Every finite CRT mask                                        | Universal theorem            |
| Finite-prefix period decomposition            | Every interval start and length                              | Universal theorem            |
| Progression-count floor formula               | Every integer interval and modulus                           | Universal theorem            |
| Inclusion–exclusion discrepancy bound         | Every finite distinct-prime exclusion system                 | Universal theorem            |
| Integer discrepancy certificate               | Every finite CRT mask                                        | Universal identity           |
| Stagewise signed recurrence                   | Every valid finite-stage counting model                      | Universal identity           |
| Exact phase-rank bound                        | Every finite periodic mask                                   | Universal theorem            |
| Maximal-gap window certificate                | Every periodic mask with positive admissible count           | Universal theorem            |
| Five-prime, 485-cell guarantee                | Any two forbidden classes at 11, 13, 17, 19, 23              | Universal theorem            |
| Direct/reverse resonance                      | Every external odd prime under the smooth-support hypotheses | Universal theorem            |
| First-owner disjoint partition                | Every finite complete proper-owner classification            | Universal finite-set theorem |
| C3b indexed finite owner queries              | Accepted HPC checkpoint                                      | Lean-accepted                |
| C4 signed QR/Shear                            | Accepted HPC checkpoint                                      | Lean-accepted                |
| Twin-Flicker T5 recurrence                    | Its defined cofactor population                              | Compiled Lean arithmetic     |
| Periodic Exclusion Capacity V1                | Tested supports, depths, multipliers and prime stages        | Finite-exact                 |
| Uniform full-owner discrepancy/capacity bound | Complete relevant physical target range                      | Active theorem target        |

## 16. Final synthesis: the arithmetic solution taking shape

The project now has a mathematically concrete route for converting Flicker behavior into strict deterministic capacity.

The central chain is

\\[ \boxed{ \text{CRT forbidden residues} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Exact periodic survivor density} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Exact finite-prefix discrepancy} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Stagewise signed recurrence} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Disjoint first-owner accounting} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Physical survivor-capacity bound}. } \\]

There are three particularly important advances.

First: the empirical Flicker measurements led to an exact finite arithmetic object,

\\[ \mathcal E(n)=LC(n)-Dn. \\]

This can be computed, compared, and certified using integers.

Second: the universal inclusion–exclusion theorem already supplies useful infinite-domain results. The five-prime example gives a precise 485-cell universal admissibility guarantee. Exact rank and maximal-gap certificates can sharpen that threshold for a specified mask.

Third: C3b and C4 provide an accepted Lean interface for translating physical owner conditions into signed residue restrictions and finite exact queries. T5 supplies the corresponding incremental signed-discrepancy structure.

The main next step is an owner-aware stage discrepancy theorem that uses exact PrefixMask remainder counts, smaller-owner competition, and square-frontier activation to produce a strict physical obstruction-capacity inequality.

That is the mathematical point at which the observed stabilization of Flicker can become a reusable arithmetic mechanism for Goldbach and Twin Prime continuance.

The research sources used for this explanation are the [Flicker, Capacity, Composite Distribution and C4 Acceptance Checkpoint](https://drive.google.com/file/d/1xFNjPGw1ktp8Nkp5xDOe5hxtz4AlsxPI/view?utm_source=chatgpt.com) and the [HPC Flicker and Paired-Owner Research Checkpoint](https://drive.google.com/file/d/1gX1JzN6KjhKRZrs9tpIbPAxLLjXqGTuL/view?utm_source=chatgpt.com). The fully worked CRT proof, maximal-gap theorem, and 485-cell consequence above are explicit arithmetic developments of the finite-exclusion framework recorded in those checkpoints.

# **PrimeEX Complementary Carries and Signed Stage Discrepancy**

### **Mathematical reference for the 5UP–MUR–OMC–FiberSpace research**

These two subjects describe different but complementary parts of the project's arithmetic.

**PrimeEX complementary carries** connect the complete prime-factor/exponent structure of an integer to its reflected complement, while retaining quotient, remainder, borrowing, carrying, and physical endpoint placement.

**Signed stage discrepancy** measures how the actual physical population changes at each prime stage relative to the ideal paired-residue survival rate. Its signed contributions combine through an exact telescoping identity.

Together, they provide a framework for tracking both **where a composite obstruction occurs** and **how its contribution changes the number of surviving physical candidates**.

The project's source material contains two specific kinds of complementary carry that should be distinguished:

- **Modular quotient/residual carries:** exact Euclidean carry and borrow during reflection \\(L+U=E\\). These are supported by the native modular and physical QR theorem chains.
- **PrimeEX exponent-depth transport:** exact divisibility and exponent information attached to the two endpoints, their cofactors, and their modular residues.

The combined PrimeEX–carry construction is a useful integration of these established structures. I will distinguish its universally valid arithmetic from the additional native cross-interface theorems proposed for integration.

## **1. The central arithmetic relationship**

Let

\\[ E=2M,\qquad M\ge3, \\]

and consider a physical candidate radius \\(R\\) with endpoints

\\[ L=M-R,\qquad U=M+R. \\]

Their fundamental conservation equation is

\\[ \boxed{L+U=2M.} \\]

For any positive modulus \\(d\\), the full modular signatures of \\(L\\) and \\(U\\) include their quotients and residues:

\\[ L=dQ_L+r_L, \qquad U=dQ_U+r_U. \\]

These coordinates satisfy the universal relationship

\\[ \boxed{ d(Q_L+Q_U)+(r_L+r_U)=E. } \\]

PrimeEX adds the prime-support and exponent information

\\[ \operatorname{PrimeEX}(L) = \\{(p,v_p(L)):p\mid L\\}, \\]

\\[ \operatorname{PrimeEX}(U) = \\{(p,v_p(U)):p\mid U\\}. \\]

Signed stage discrepancy then aggregates the effects of proper prime obstructions across this same physical carrier.

The central signed survival formula is

\\[ \boxed{ G(M)=I\_{\mathrm{physical}}(M)-D\_{\mathrm{physical}}(M), } \\]

where \\(G(M)\\) is the exact number of canonical Goldbach witnesses, \\(I\_{\mathrm{physical}}\\) is the native ideal paired-sieve mass, and \\(D\_{\mathrm{physical}}\\) is the cumulative signed correction.

The October 17 K07-002 source review records the corresponding native theorem

\\[ \boxed{ D\_{\mathrm{modular}}(M) = D\_{\mathrm{physical}}(M). } \\]

These equations connect modular coordinates, first-owner populations, and physical Goldbach cardinality. The latter equality and the Goldbach-cardinality identity are stated in the inspected native Lean source for their indicated domains.

# **Part I — PrimeEX complementary carries**

## **2. Native PrimeEX coordinates**

For any positive integer \\(N\\), unique prime factorization gives

\\[ \boxed{ N=\prod\_{p\in\operatorname{supp}(N)}p^{e_p(N)}. } \\]

Here

\\[ e_p(N)=v_p(N) \\]

is the native prime exponent.

The native distinct-support and total-depth statistics are

\\[ \boxed{ \omega\_{\rm5UP}(N)=|\operatorname{supp}(N)| } \\]

and

\\[ \boxed{ \Omega\_{\rm5UP}(N)=\sum_pe_p(N). } \\]

For a composite number, the Unit Procession also retains

\\[ \boxed{ \operatorname{LPF}(N)=\min\operatorname{supp}(N) } \\]

and

\\[ \boxed{ Z(N)=\frac{N}{\operatorname{LPF}(N)}. } \\]

The PrimeEX representation preserves a distinction between prime support and exponent multiplicity. A number such as \\(45=3^2\cdot5\\) has

\\[ \omega\_{\rm5UP}(45)=2,\qquad \Omega\_{\rm5UP}(45)=3. \\]

Its first owner is 3, while its PrimeEX profile retains both the 3-depth of 2 and the 5-depth of 1.

**Universal theorem:** For every integer \\(N\ge2\\), the prime-support/exponent representation uniquely reconstructs \\(N\\).

The project's K08-008 source review also documents exact native realization, signature-minimum, support reconstruction, GPF, and exponent-depth results.

## **3. The basic complementary quotient–remainder theorem**

Let

\\[ E=dQ+s, \qquad L=dA+r, \\]

where

\\[ d>0,\qquad0\le r,s\<d,\qquad0\le L\le E. \\]

Set

\\[ U=E-L. \\]

Then

\\[ U=d(Q-A)+(s-r). \\]

There are two exact cases.

### **Case A — Complement without borrowing**

When \\(r\le s\\),

\\[ \boxed{ U=d(Q-A)+(s-r). } \\]

Therefore,

\\[ \boxed{ Q_U=Q-A,\qquad r_U=s-r. } \\]

### **Case B — Complement with borrowing**

When \\(r>s\\),

\\[ U=d(Q-A-1)+(s+d-r). \\]

Therefore,

\\[ \boxed{ Q_U=Q-A-1,\qquad r_U=s+d-r. } \\]

Combining the cases,

\\[ \boxed{ (Q_U,r_U)= \begin{cases} (Q-A,\ s-r),&r\le s,\\\ (Q-A-1,\ s+d-r),&r>s. \end{cases} } \\]

This is the exact OMC complementary-borrow formula recorded in the project's S03 mathematical/source review as equation S03.7.

It is valid for every integer scale satisfying the displayed domain.

### **Proof**

Euclidean division requires

\\[ 0\le r_U\<d. \\]

When \\(r\le s\\), the difference \\(s-r\\) already lies in this interval.

When \\(r>s\\), adding \\(d\\) yields

\\[ 0\<s+d-r\<d. \\]

The quotient decreases by one to preserve the original integer \\(U\\).

The two branches follow by Euclidean uniqueness.

## **4. Complementary carry and borrow in midpoint coordinates**

The preceding theorem becomes especially informative when both endpoints are expressed relative to the midpoint.

Write

\\[ M=dq+s,\qquad R=dt+r, \\]

with

\\[ 0\le s,r\<d. \\]

Define the lower-side borrow indicator

\\[ \boxed{ b_d(M,R)=\mathbf1\_{\\{r>s\\}}. } \\]

Define the upper-side carry indicator

\\[ \boxed{ c_d(M,R)= \left\lfloor\frac{s+r}{d}\right\rfloor = \mathbf1\_{\\{s+r\ge d\\}}. } \\]

The exact lower endpoint coordinates are

\\[ \boxed{ Q_L=q-t-b_d, } \\]

\\[ \boxed{ r_L=s-r+d\\,b_d. } \\]

The exact upper endpoint coordinates are

\\[ \boxed{ Q_U=q+t+c_d, } \\]

\\[ \boxed{ r_U=s+r-d\\,c_d. } \\]

Adding their quotient coordinates gives

\\[ \boxed{ Q_L+Q_U=2q+c_d-b_d. } \\]

Adding their remainders gives

\\[ \boxed{ r_L+r_U=2s+d(b_d-c_d). } \\]

Thus

\\[ \begin{aligned} d(Q_L+Q_U)+r_L+r_U &=d(2q+c_d-b_d)+2s+d(b_d-c_d)\\\ &=2dq+2s\\\ &=2M. \end{aligned} \\]

The borrow and carry terms cancel exactly in the reconstructed integer sum.

This gives a useful **complementary carry conservation identity**:

\\[ \boxed{ d(c_d-b_d)+(r_L+r_U-2s)=0. } \\]

It holds for every positive modulus and every legal midpoint/radius pair.

### **Interpretation**

The lower and upper endpoint modular processes are coupled through the same midpoint residue \\(s=M\bmod d\\).

A change in the lower quotient caused by borrowing is reflected in the sum of endpoint residues.

A change in the upper quotient caused by carrying is compensated by the corresponding reduction of its remainder.

The exact pair contains all of this information even when its reduced residue signature has only one or two coordinates.

## **5. Worked carry example**

Let

\\[ M=30,\qquad R=9,\qquad d=7. \\]

Then

\\[ L=21,\qquad U=39, \qquad L+U=60. \\]

The midpoint and radius coordinates are

\\[ 30=7\cdot4+2, \\]

\\[ 9=7\cdot1+2. \\]

Thus

\\[ q=4,\ s=2,\ t=1,\ r=2. \\]

The lower borrow is zero because \\(r=s\\).

The upper carry is zero because \\(s+r=4<7\\).

Therefore

\\[ Q_L=4-1=3,\quad r_L=0, \\]

\\[ Q_U=4+1=5,\quad r_U=4. \\]

We recover

\\[ 21=7\cdot3+0, \\]

\\[ 39=7\cdot5+4. \\]

Now change the physical radius to \\(R=11\\), retaining \\(M=30,d=7\\).

Then

\\[ R=7\cdot1+4, \\]

so \\(r=4>s=2\\), giving a lower borrow of 1.

Also \\(s+r=6<7\\), giving an upper carry of 0.

Therefore

\\[ L=19=7\cdot2+5, \\]

\\[ U=41=7\cdot5+6. \\]

The complementary relation remains

\\[ \boxed{19+41=60.} \\]

The quotient sum changes from 8 to 7, while the residue sum changes from 4 to 11. Together they preserve the target exactly.

## **6. PrimeEX exponent visibility through modular anchors**

The complementary QR representation reconstructs the absolute endpoint integer. PrimeEX supplies its prime-factor exponent profile.

For prime \\(p\\), define

\\[ e_N(p)=v_p(N). \\]

For any integer \\(a\ge0\\),

\\[ \boxed{ p^a\mid N \iff N\bmod p^a=0. } \\]

For positive \\(N\\), the exact exponent frontier is

\\[ \boxed{ e_N(p)=a \iff p^a\mid N\ \land\ p^{a+1}\nmid N. } \\]

Equivalently,

\\[ \boxed{ e_N(p)=a \iff N\bmod p^a=0\ \land\ N\bmod p^{a+1}\ne0. } \\]

These are universal prime-power arithmetic identities.

### **6.1 The anchor visibility theorem**

Let \\(B\\) be a positive anchor and suppose

\\[ p^a\mid B. \\]

Then

\\[ \boxed{ (N\bmod B)\bmod p^a=N\bmod p^a. } \\]

Hence

\\[ \boxed{ p^a\mid N \iff (N\bmod B)\bmod p^a=0. } \\]

The K08-008 source review documents this theorem in `TrackF_EX_BoundedDepthCoordinates.lean`, together with its native exponent-frontier theorems.

For a prime \\(p\\) and positive carrier and anchor, the visible depth is

\\[ \boxed{ d_B(N,p)=\min(e_N(p),e_B(p)). } \\]

The source theorem states

\\[ \boxed{ a\le d_B(N,p) \iff p^a\mid N\ \land\ p^a\mid B. } \\]

When

\\[ d_B(N,p)\<e_B(p), \\]

the visible depth equals the actual native exponent:

\\[ \boxed{d_B(N,p)=e_N(p).} \\]

When the visible depth reaches the anchor's exponent depth, it certifies

\\[ \boxed{e_N(p)\ge e_B(p).} \\]

This is the exact interpretation of an anchor's exponent-depth visibility.

### **6.2 Example: the primorial depth boundary**

Consider

\\[ N_1=9,\qquad N_2=39. \\]

Both have the same remainder modulo 30:

\\[ 9\bmod30=39\bmod30=9. \\]

Their native 3-exponents differ:

\\[ v_3(9)=2,\qquad v_3(39)=1. \\]

The anchor \\(B=30\\) contains one factor of 3:

\\[ v_3(30)=1. \\]

Consequently,

\\[ d\_{30}(9,3)=d\_{30}(39,3)=1. \\]

Using the deeper anchor \\(B=90\\),

\\[ v_3(90)=2. \\]

Then

\\[ d\_{90}(9,3)=2, \\]

\\[ d\_{90}(39,3)=1. \\]

The anchor now distinguishes the two exponent depths.

The complete quotient/remainder pairs also distinguish the original integers:

\\[ 9=30\cdot0+9, \\]

\\[ 39=30\cdot1+9. \\]

This example is explicitly preserved in K08-008.

**Application:** An arbitrary anchor can retain all native exponent information through the complete QR coordinate, while the residue alone provides prime-power visibility up to the anchor's corresponding exponent depth.

## **7. PrimeEX complementary valuation rules**

There is an additional precise mathematical relationship between the PrimeEX profiles of the target and its complementary endpoints.

For positive endpoints

\\[ L+U=E, \\]

fix a prime \\(p\\).

Define

\\[ a=v_p(E),\qquad b=v_p(L),\qquad c=v_p(U). \\]

Since

\\[ U=E-L, \\]

the \\(p\\)-adic valuation satisfies

\\[ \boxed{ v_p(U)\ge\min(v_p(E),v_p(L)). } \\]

Furthermore, whenever

\\[ v_p(E)\ne v_p(L), \\]

the valuation is exactly the smaller of the two:

\\[ \boxed{ v_p(U)=\min(v_p(E),v_p(L)). } \\]

The symmetric statements hold on exchanging \\(L\\) and \\(U\\).

### **Proof of the equality rule**

Suppose

\\[ v_p(E)=a\<b=v_p(L). \\]

Write

\\[ E=p^ae,\qquad L=p^b\ell, \\]

where \\(p\nmid e\\) and \\(p\nmid\ell\\).

Then

\\[ U=p^a(e-p^{b-a}\ell). \\]

The expression in parentheses is coprime to \\(p\\), because the first term is a unit modulo \\(p\\) and the second is divisible by \\(p\\).

Thus

\\[ v_p(U)=a. \\]

The other ordering is symmetric.

### **7.1 Equal-depth complementary cancellation**

If

\\[ v_p(E)=v_p(L)=a, \\]

write

\\[ E=p^ae,\qquad L=p^a\ell \\]

with \\(p\nmid e\ell\\).

Then

\\[ \boxed{ v_p(U)=a+v_p(e-\ell). } \\]

The difference of the unit parts determines how much additional exponent depth appears in the complement.

This can be viewed as a **prime-exponent complementary carry**: cancellation at one \\(p\\)-adic digit can promote the complementary endpoint into a deeper prime-power zero fiber.

It is a universal arithmetic consequence of unique prime factorization and the valuation laws.

### **Example: complementary 3-depth**

Take

\\[ E=60,\qquad L=15,\qquad U=45. \\]

Then

\\[ v_3(E)=1,\qquad v_3(L)=1, \\]

while

\\[ v_3(U)=2. \\]

Indeed,

\\[ 60=3\cdot20, \\]

\\[ 15=3\cdot5, \\]

and

\\[ 45=3(20-5)=3\cdot15=3^2\cdot5. \\]

The unit-part subtraction supplies an additional factor of 3.

For comparison, the pair

\\[ 21+39=60 \\]

has

\\[ v_3(21)=1,\qquad v_3(39)=1. \\]

Both pairs satisfy the same target divisibility condition, and their complementary unit residues give different exponent-depth outcomes.

This provides an exact explanation for additional prime-power depth along resonant endpoint pairs.

## **8. Prime-power resonance and complementary carries**

The two Goldbach endpoints satisfy

\\[ L+U=E. \\]

For every prime power \\(p^a\\),

\\[ \boxed{ p^a\mid L\ \land\ p^a\mid U \iff p^a\mid L\ \land\ p^a\mid E. } \\]

Equivalently, shared \\(p^a\\)-divisibility occurs precisely when

\\[ L\equiv0\pmod{p^a} \\]

and

\\[ E\equiv0\pmod{p^a}. \\]

This extends the paired-ray collision law from prime stages to arbitrary prime-power depth.

The native prime-stage resonance count is

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

The deeper prime-power counterpart is

\\[ \boxed{ \nu\_{p^a}(E)= \begin{cases} 1,&p^a\mid E,\\\ 2,&p^a\nmid E. \end{cases} } \\]

The higher-depth sequence

\\[ \nu_p(E),\nu\_{p^2}(E),\nu\_{p^3}(E),\ldots \\]

therefore records precisely where the paired reflected residue classes remain merged and where they separate.

For positive \\(E\\), the transition is determined by its native exponent \\(v_p(E)\\).

### **Application to Exact Species**

A shared prime stage may contribute one distinct obstruction label to the paired MUR incidence ledger while carrying different exponent depths on the lower and upper endpoints.

Thus the complete state can retain

\\[ \boxed{ \bigl( p,\ v_p(E),\ v_p(L),\ v_p(U),\ b\_{p^a}(M,R),\ c\_{p^a}(M,R) \bigr). } \\]

This is a proposed enriched PrimeEX carry state built from exact arithmetic coordinates.

It preserves the distinction between a single paired prime-stage strike and the multiplicity of that prime in either endpoint.

## **9. Quotient carries, exponent depth, and native physical species**

The native K08-008 and S03 source reviews identify several closely related theorem families:

| Native theorem family                                             | Mathematical role                             | Evidence                              |
| ----------------------------------------------------------------- | --------------------------------------------- | ------------------------------------- |
| `quotient_residual_exact`                                         | Complete quotient/remainder reconstruction    | Inspected Lean theorem                |
| `exact_power_frontier_iff_residues`                               | Exact prime-power depth test                  | Inspected Lean theorem                |
| `anchor_residue_preserves_power`                                  | Certified anchor visibility                   | Inspected Lean theorem                |
| `visibleDepth_at_least_iff`                                       | Minimum of carrier and anchor exponent depths | Inspected Lean theorem                |
| `signature_complement_noBorrow` / `signature_complement_borrow`   | Exact complementary QR transfer               | Inspected source chain                |
| `radiusQRState_quotient_carry`                                    | Physical radius QR carry relation             | Registered native source declaration  |
| `radiusQRState_upper_noBorrow` / `radiusQRState_upper_withBorrow` | Complementary endpoint QR cases               | Registered native source declarations |
| `ownerPhaseCell` and `speciesPhaseCell` theorems                  | Phase-resolved owner/species partitions       | Registered native source declarations |

The physical carry and PrimeEX depth structures can be joined by a typed state retaining both endpoint integers, their QR coordinates, and their native factorization profiles.

The combined state is especially useful when two physical candidates share a modular phase but have different absolute factor species.

For example,

\\[ 31\equiv91\pmod{30}, \\]

while 31 is prime and

\\[ 91=7\cdot13 \\]

is a mixed semiprime.

This is why a source-to-species transport should retain the complete integer and its native factorization in addition to the residue.

**Sources:** [K08-008 — Native PrimeEX, Bounded Depth, and Signed Physical Transport](https://drive.google.com/file/d/1BmCr1Pm9uzDGwMZbdy9TNm6ZTWZJqloY/view?utm_source=chatgpt.com) and [S03 — Full Modular OMC, Ordered Cosets and Complementary Borrow](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com).

# **Part II — Signed stage discrepancy**

## **10. The physical prime-stage population**

For the canonical odd physical carrier at midpoint \\(M\ge3\\), define

\\[ \boxed{ \mathcal U_M = \\{R:0\le R\le M-3,\ R\bmod2\ne M\bmod2\\}. } \\]

Its cardinality is

\\[ \boxed{ A(M)= \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

The associated endpoints are

\\[ L_R=M-R,\qquad U_R=M+R. \\]

Let the active odd prime-stage inventory be

\\[ \boxed{ \mathcal P_M = \\{p:p\text{ odd prime},\ p\le\lfloor\sqrt{2M}\rfloor\\}. } \\]

Every composite odd endpoint in the physical carrier has a proper prime factor in this inventory.

At stage \\(p\\), define the proper obstruction set

\\[ \boxed{ H_p= \\{R\in\mathcal U_M: (p\mid L_R\land p\<L_R) \lor (p\mid U_R\land p\<U_R) \\}. } \\]

Let \\(B_p\\) be the physical candidates surviving all earlier active stages.

The newly obstructed positions are

\\[ \boxed{ N_p=B_p\cap H_p. } \\]

Write

\\[ S_p=|B_p|, \qquad n_p=|N_p|. \\]

The exact physical stage recurrence is

\\[ \boxed{ S\_{\operatorname{next}(p)} = S_p-n_p. } \\]

These quantities count distinct physical radii.

## **11. The paired ideal residue rate**

At an odd prime stage \\(p\\), the lower and upper raw divisibility rays are

\\[ R\equiv M\pmod p, \\]

\\[ R\equiv-M\pmod p. \\]

The rays coincide when

\\[ p\mid2M. \\]

Their number of distinct residue classes is

\\[ \boxed{ \nu_p(2M)= \begin{cases} 1,&p\mid2M,\\\ 2,&p\nmid2M. \end{cases} } \\]

The complete-period paired survival fraction is

\\[ \boxed{ f_p(M)=\frac{p-\nu_p(2M)}p =1-\frac{\nu_p(2M)}p. } \\]

For instance:

- A stage \\(p=3\\) dividing \\(2M\\) has ideal fraction \\(2/3\\).
- A stage \\(p=3\\) coprime to \\(2M\\) has ideal fraction \\(1/3\\).
- A stage \\(p=7\\) with two distinct rays has ideal fraction \\(5/7\\).

These fractions are exact CRT complete-period proportions. Signed discrepancy records the relationship between those fractions and the actual physical population at its real placement.

## **12. Definition of signed stage discrepancy**

The project's integer-scaled local discrepancy is

\\[ \boxed{ \Delta_p(M) = p\\,n_p-\nu_p(2M)S_p. } \\]

This is the difference between the actual number of newly blocked physical candidates, multiplied by \\(p\\), and the corresponding ideal residue incidence amount.

Equivalently,

\\[ \boxed{ \frac{\Delta_p(M)}p = n_p-\frac{\nu_p(2M)}pS_p. } \\]

This expression retains its arithmetic sign.

- When \\(\Delta_p>0\\), the actual new-hit count exceeds the ideal stage amount.
- When \\(\Delta_p=0\\), the actual new-hit count equals that amount.
- When \\(\Delta_p<0\\), the physical stage preserves more candidates than the ideal rate predicts.

For an all-target physical certificate, both favorable and unfavorable discrepancies enter the same signed telescope.

### **12.1 Exact stage identity**

By the survivor recurrence,

\\[ S\_{\mathrm{after}}=S_p-n_p. \\]

Substitute

\\[ n_p=\frac{\nu_p S_p+\Delta_p}{p}. \\]

Then

\\[ \begin{aligned} S\_{\mathrm{after}} &=S_p-\frac{\nu_pS_p+\Delta_p}{p}\\\ &=\frac{p-\nu_p}{p}S_p-\frac{\Delta_p}{p}. \end{aligned} \\]

Thus

\\[ \boxed{ S\_{\mathrm{after}} = f_pS_p-\frac{\Delta_p}{p}. } \\]

This is the fundamental signed stage-discrepancy identity.

**Universal scope:** Every finite physical candidate population and active prime stage for which \\(S_p,n_p\\) represent the exact before-set and newly blocked set.

It is a finite-set conservation identity expressed in real or rational arithmetic.

## **13. The complete signed telescope**

Order the active odd prime stages:

\\[ p_1\<p_2<\cdots\<p_t. \\]

Let

\\[ f_i=\frac{p_i-\nu\_{p_i}(2M)}{p_i} \\]

and

\\[ \Delta_i=p_i n_i-\nu\_{p_i}(2M)S_i. \\]

At each stage,

\\[ S\_{i+1}=f_iS_i-\frac{\Delta_i}{p_i}. \\]

Repeated substitution yields

\\[ \boxed{ S\_{t+1} = S_1\prod\_{i=1}^{t}f_i - \sum\_{i=1}^{t} \frac{\Delta_i}{p_i} \prod\_{j=i+1}^{t}f_j. } \\]

The original population is

\\[ S_1=A(M). \\]

The final physical survivor population is the actual Goldbach witness set.

Define the ideal physical mass

\\[ \boxed{ I\_{\rm physical}(M) = A(M)\prod\_{p\in\mathcal P_M}f_p(M). } \\]

Define the cumulative signed discrepancy

\\[ \boxed{ D\_{\rm physical}(M) = \sum\_{p\in\mathcal P_M} \frac{\Delta_p(M)}p \prod\_{\substack{q\in\mathcal P_M\\\q>p}}f_q(M). } \\]

Then

\\[ \boxed{ G(M)= I\_{\rm physical}(M) - D\_{\rm physical}(M). } \\]

This is the exact finite-stage telescoping identity for every \\(M\ge3\\).

### **13.1 Why the later-stage weights occur**

A discrepancy introduced at stage \\(p\\) affects the number entering every subsequent stage.

Its contribution therefore carries the multiplicative survival factors of the later stages.

The weight attached to \\(\Delta_p\\) is

\\[ \boxed{ w_p(M)= \frac1p \prod\_{\substack{q\in\mathcal P_M\\\q>p}}f_q(M). } \\]

For odd prime stages, these weights are positive.

Thus

\\[ \boxed{ D\_{\rm physical}(M) = \sum\_{p\in\mathcal P_M}w_p(M)\Delta_p(M). } \\]

The overall discrepancy is a signed weighted sum, rather than an unsigned total of individual stage errors.

## **14. Exact Goldbach positivity criterion**

The native identity gives

\\[ G(M)=I\_{\rm physical}(M)-D\_{\rm physical}(M). \\]

Because \\(G(M)\\) is a nonnegative integer, the following equivalence holds:

\\[ \boxed{ G(M)>0 \iff D\_{\rm physical}(M)\<I\_{\rm physical}(M). } \\]

The countercase equality is

\\[ \boxed{ G(M)=0 \iff D\_{\rm physical}(M)=I\_{\rm physical}(M). } \\]

These are exact universal equivalences for every \\(M\ge3\\).

The K07-002 native modular adapter proves

\\[ \boxed{ D\_{\rm modular}(M)=D\_{\rm physical}(M). } \\]

Consequently,

\\[ \boxed{ G(M)>0 \iff D\_{\rm modular}(M)\<I\_{\rm physical}(M). } \\]

This is the signed stage-discrepancy closure interface already present in the source-inspected native theorem chain.

A universally certified strict discrepancy inequality for all \\(M\ge M_0\\), together with a finite base, would supply the corresponding all-even Goldbach theorem.

## **15. Worked example — target&#x20;**\\(E=34\\)

Take

\\[ M=17,\qquad E=34. \\]

The physical carrier has

\\[ A(17)=\left\lfloor\frac{16}{2}\right\rfloor=8 \\]

candidate radii.

The active odd stages are 3 and 5.

The K07-002 ledger gives

| Stage     | Before \\(S_p\\) | Raw hits | New hits \\(n_p\\) | Prior hits | Endpoint correction | After |
| --------- | ---------------- | -------- | ------------------ | ---------- | ------------------- | ----- |
| \\(p=3\\) | 8                | 5        | 4                  | 0          | 1                   | 4     |
| \\(p=5\\) | 4                | 3        | 0                  | 2          | 1                   | 4     |

Since neither 3 nor 5 divides 34,

\\[ \nu_3=\nu_5=2. \\]

At stage 3,

\\[ \Delta_3=3(4)-2(8)=-4. \\]

At stage 5,

\\[ \Delta_5=5(0)-2(4)=-8. \\]

The ideal physical mass is

\\[ \begin{aligned} I\_{\rm physical}(17) &=8\left(\frac{3-2}{3}\right) \left(\frac{5-2}{5}\right)\\\ &=\frac85. \end{aligned} \\]

The cumulative discrepancy is

\\[ \begin{aligned} D\_{\rm physical}(17) &=\frac{-4}{3}\frac35+\frac{-8}{5}\\\ &=-\frac{12}{5}. \end{aligned} \\]

The final survivor count is

\\[ \boxed{ G(17)=\frac85-\left(-\frac{12}{5}\right)=4. } \\]

The actual pairs are

\\[ \boxed{ (3,31),\ (5,29),\ (11,23),\ (17,17). } \\]

This displays how favorable stage discrepancies accumulate to a larger physical survivor count than the ideal complete-period mass.

## **16. Worked example — target&#x20;**\\(E=60\\)

Now take

\\[ M=30,\qquad E=60. \\]

The physical carrier has 14 positions.

The active odd prime stages are 3, 5, and 7.

The K07-002 ledger gives:

| Stage | Before | New | \\(\nu_p(60)\\) | Signed discrepancy \\(\Delta_p\\) | After |
| ----- | ------ | --- | --------------- | --------------------------------- | ----- |
| 3     | 14     | 5   | 1               | \\(15-14=1\\)                     | 9     |
| 5     | 9      | 2   | 1               | \\(10-9=1\\)                      | 7     |
| 7     | 7      | 1   | 2               | \\(7-14=-7\\)                     | 6     |

The ideal mass is

\\[ \begin{aligned} I\_{\rm physical}(30) &=14\cdot\frac23\cdot\frac45\cdot\frac57\\\ &=\frac{16}{3}. \end{aligned} \\]

The signed correction is

\\[ \begin{aligned} D\_{\rm physical}(30) &= \frac13\frac45\frac57 + \frac15\frac57 - \frac77\\\ &=\frac4{21}+\frac17-1\\\ &=-\frac23. \end{aligned} \\]

Therefore,

\\[ \boxed{ G(30)=\frac{16}{3}-\left(-\frac23\right)=6. } \\]

The actual pairs are

\\[ \boxed{ (7,53),\ (13,47),\ (17,43),\ (19,41),\ (23,37),\ (29,31). } \\]

This example contains positive stage discrepancies at 3 and 5 and a larger negative discrepancy at 7.

The final survivor count follows from their exact weighted combination.

## **17. Raw incidence, prior overlap, and signed discrepancy**

The native physical ledger distinguishes raw modular hits from proper new-owner hits.

At stage \\(p\\), let

\\[ R_p^{\rm raw} \\]

be the raw divisibility-hit set.

Its exact partition is

\\[ \boxed{ R_p^{\rm raw} = N_p\ \dot\cup\ O_p\ \dot\cup\ C_p, } \\]

where \\(O_p\\) represents prior proper hits and \\(C_p\\) represents endpoint-equality correction.

The raw hit count is

\\[ h_p=|N_p|+|O_p|+|C_p|. \\]

Define the raw signed error

\\[ \boxed{ \varepsilon_p^{\rm raw} = ph_p-\nu_pS_p. } \\]

Substitution into the stage discrepancy gives

\\[ \begin{aligned} \Delta_p &=p|N_p|-\nu_pS_p\\\ &=\varepsilon_p^{\rm raw} -p|O_p|-p|C_p|. \end{aligned} \\]

Hence the exact identity is

\\[ \boxed{ \Delta_p+p|O_p|+p|C_p| = \varepsilon_p^{\rm raw}. } \\]

This shows how the native proper-stage discrepancy is obtained from the raw modular phase error by including the prior-overlap and endpoint-correction accounting.

The K07-002 adapter further decomposes prior hits:

\\[ O_p=O_p^{\rm same}\ \dot\cup\ O_p^{\rm cross}. \\]

Therefore,

\\[ \boxed{ \Delta_p + p|O_p^{\rm same}| + p|O_p^{\rm cross}| + p|C_p| = \varepsilon_p^{\rm raw}. } \\]

This is an exact connection among signed discrepancy, owner classifications, and modular ray incidence.

At \\(E=60,p=7\\), the raw ledger gives four raw hits, one new hit, two prior hits, and one endpoint correction.

The raw signed error is

\\[ \varepsilon_7^{\rm raw} =7(4)-2(7)=14. \\]

The correction total is

\\[ 7(2+1)=21. \\]

Thus

\\[ \boxed{\Delta_7=14-21=-7.} \\]

This is a concrete example of the owner-overlap corrections changing the sign of the local stage discrepancy.

# **Part III — Signed modular phases and exact averaging**

## **18. Complete-orbit phase cancellation**

The signed stage discrepancy has a useful relationship to CRT translation phases.

Fix a finite population \\(S\\) of integer offsets and an odd prime \\(p\\).

For each translation phase \\(a\bmod p\\), let

\\[ H_p(a)= \\#\\{R\in S: R+a\equiv M\text{ or }-M\pmod p\\}. \\]

Write \\(\nu_p\\) for the number of distinct forbidden classes.

Every fixed offset \\(R\\) encounters exactly \\(\nu_p\\) forbidden classes as \\(a\\) runs through a complete residue cycle modulo \\(p\\).

Therefore, by double counting,

\\[ \boxed{ \sum\_{a=0}^{p-1}H_p(a)=\nu_p|S|. } \\]

Define the translated raw phase error

\\[ \boxed{ \varepsilon_p(a) = pH_p(a)-\nu_p|S|. } \\]

Summing over the complete phase orbit gives

\\[ \begin{aligned} \sum\_{a=0}^{p-1}\varepsilon_p(a) &= p\sum\_{a=0}^{p-1}H_p(a) -p\nu_p|S|\\\ &=0. \end{aligned} \\]

Thus,

\\[ \boxed{ \sum\_{a=0}^{p-1}\varepsilon_p(a)=0. } \\]

This is an exact universal finite-translation identity for a fixed population and complete modulus orbit.

### **18.1 CRT period replication**

Let \\(P\\) be a positive period divisible by \\(p\\), and suppose the translated error function is \\(p\\)-periodic.

Then

\\[ \boxed{ \sum\_{a=0}^{P-1}\varepsilon_p(a) = \frac Pp \sum\_{a=0}^{p-1}\varepsilon_p(a) =0. } \\]

For the full prime-stage family, take

\\[ P=\prod\_{p\in\mathcal P_M}p. \\]

Because the stage weights \\(w_p\\) are independent of the anchor phase, their weighted raw errors also have zero complete-period sum:

\\[ \boxed{ \sum\_{a=0}^{P-1} \sum\_{p\in\mathcal P_M}w_p\varepsilon_p(a)=0. } \\]

This is the basis of the CRT phase-cancellation route in the project's K09-001 source review.

## **19. Raw-average to signed-average transport**

Suppose the translated stage data satisfy the exact partition

\\[ H_p(a)=N_p(a)+O_p(a), \\]

where \\(O_p(a)\\) includes the complete correction appropriate to the chosen translated raw and strict predicates.

Then

\\[ \Delta_p(a) = \varepsilon_p(a)-pO_p(a). \\]

Because \\(O_p(a)\ge0\\),

\\[ \boxed{ \Delta_p(a)\le\varepsilon_p(a). } \\]

Multiplying by the nonnegative signed-discrepancy stage weights and summing gives

\\[ \boxed{ D(a)\le E\_{\rm raw}(a). } \\]

The complete CRT orbit average consequently satisfies

\\[ \boxed{ \frac1P\sum\_{a=0}^{P-1}D(a)\le0. } \\]

This is a universal conditional mathematical theorem: the stated fixed-population, hit-partition, period-replication, and weight hypotheses determine the conclusion.

### **19.1 Finite averaging extraction**

For a nonempty finite family \\(A\\) and real-valued function \\(D\\),

\\[ \boxed{ \frac1{|A|}\sum\_{a\in A}D(a)\<T \quad\Longrightarrow\quad \exists a\in A:\ D(a)\<T. } \\]

The proof is the standard finite average inequality: at least one term is at most the average.

The K09-001 extraction theorem specializes this principle to a positive ideal survival threshold and a corresponding physical-target bridge.

The precise receiving premise is an inequality connecting each translated telescope to the actual Goldbach cardinality at the target. This bridge is the mathematical condition that turns a selected favorable CRT translation phase into a physically realized witness.

The project's K09-009 review preserves the same distinction between fixed-target physical first-owner stages and translated phase functions.

This provides a clear development direction: **combine phase cancellation with an exact translated-owner/physical-placement bridge, retaining every endpoint and owner guard.**

**Sources:** [K09-001 — CRT Phase Counts and Signed Cancellation](https://drive.google.com/file/d/1o4slnZ27IlNh-DlVi-uxhiQtUOFoqoE1/view?utm_source=chatgpt.com) and [K09-009 — Physical Ownership and Conditional CRT Bridges](https://drive.google.com/file/d/1Dja0bYz7z5dh0hNVg3qP1iQpriMBRfUu/view?utm_source=chatgpt.com).

# **Part IV — Signed target advancement and complementary carrying**

## **20. Two distinct physical movements**

There are two important ways to move a Goldbach candidate.

### **20.1 Fixed-target physical Wave movement**

Keep \\(E=2M\\) fixed and advance the lower endpoint by an admissible displacement \\(h\\):

\\[ L'=L+h,\qquad U'=U-h. \\]

The radius changes according to

\\[ R'=R-h. \\]

The endpoint product is

\\[ C=LU=M^2-R^2. \\]

Its exact change is

\\[ \begin{aligned} C' &=(L+h)(U-h)\\\ &=LU+h(U-L)-h^2. \end{aligned} \\]

Therefore,

\\[ \boxed{ C'-C=h(U-L)-h^2. } \\]

If \\(h=W\\) is a primorial or other modular period, this identity describes the exact product change across corresponding physical Wave positions.

It holds for every legal shifted pair.

### **20.2 Advancing the target while retaining the lower source**

Now increase the midpoint from \\(M\\) to \\(M+k\\).

Transport the radius by

\\[ \boxed{ R\longmapsto R+k. } \\]

Then

\\[ L'=M+k-(R+k)=M-R=L, \\]

so the lower endpoint is preserved.

The upper endpoint becomes

\\[ U'=M+k+(R+k)=U+2k. \\]

Thus

\\[ \boxed{ L'=L,\qquad U'=U+2k. } \\]

The endpoint product changes by

\\[ \boxed{ C'=C+2kL. } \\]

This is the exact physical shear used by ESR6.

Its mathematical distinction from fixed-target Wave motion is important: one moves within a single Goldbach target; the other moves between different even targets while retaining the same lower source.

## **21. Signed witness gain, loss, and entrant identity**

Let

\\[ W(M)=|\operatorname{witnessRadii}(M)|. \\]

Transport the old witness population by \\(R\mapsto R+k\\).

At the new midpoint, define:

- \\(L(M,k)\\): transported old witnesses lost from the new witness population.
- \\(G(M,k)\\): newly gained witnesses among carried positions.
- \\(I(M,k)\\): witnesses contributed by new entrant positions.

The native signed finite-set balance is

\\[ \boxed{ W(M+k)+L(M,k) = W(M)+G(M,k)+I(M,k). } \\]

This is a universal finite-set identity for every \\(M\ge3\\) and \\(k\ge0\\), with the source's exact physical carrier definitions.

It is implemented in `TrackF_ES_SignedPhysicalContinuance.lean` through the `population_signed_balance` and `witness_signed_balance` theorem chain.

### **21.1 One-step target advancement**

For \\(k=1\\), a new lower-source position enters the physical carrier exactly when \\(M+1\\) is an odd eligible midpoint.

The new candidate is the diagonal

\\[ (M+1,M+1). \\]

It contributes a witness exactly when \\(M+1\\) is prime.

Therefore the derived one-step identity is

\\[ \boxed{ I(M,1)=\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}}. } \\]

The signed balance becomes

\\[ \boxed{ W(M+1)+L(M,1) = W(M)+G(M,1) +\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}}. } \\]

This is the exact one-step source-retaining continuation formula.

For example, the transition from \\(M=5\\) to \\(M=6\\) has

\\[ W(5)=2,\qquad W(6)=1. \\]

The signed balance records one lost witness, zero gained carried witnesses, and zero entrant witnesses.

The formula describes both increases and decreases in the witness population using the same finite-set arithmetic.

## **22. Signed capacity reserve with a physical overcount correction**

The October 23 S14 continuation introduces another signed quantity associated with ESR6 and the refined physical capacity construction.

Let

\\[ D_6(M) \\]

be the native C6 source demand.

Let

\\[ T(M) \\]

be the true fresh-tail population.

Let

\\[ C\_{\rm wheel}(M) \\]

be an independently computed physical clipped-wheel capacity ceiling.

Define the nonnegative capacity overcount

\\[ \boxed{ \sigma(M)=C\_{\rm wheel}(M)-T(M). } \\]

Define the signed reserve

\\[ \boxed{ Z(M)=D_6(M)-C\_{\rm wheel}(M). } \\]

The native demand partition gives

\\[ D_6(M)=W(M)+T(M). \\]

Consequently,

\\[ \boxed{ Z(M)=W(M)-\sigma(M) } \\]

and

\\[ \boxed{ W(M)=Z(M)+\sigma(M). } \\]

Substitute this identity at \\(M\\) and \\(M+1\\) into the ESR6 one-step signed witness balance.

The resulting equation is

\\[ \boxed{ \begin{aligned} &Z(M+1)+L(M,1)+\sigma(M+1)\\\ &\qquad= Z(M)+G(M,1) +\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}} +\sigma(M). \end{aligned} } \\]

This is an exact signed reserve-transport identity under the stated native demand and capacity partitions.

The formula retains the physical overcount at both targets, making the change in the independent capacity ceiling explicit.

### **22.1 Positivity receiver**

A sufficient condition is

\\[ \boxed{ \begin{aligned} L(M,1)+\sigma(M+1) < &\ Z(M)+G(M,1)\\\ &+\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}} +\sigma(M). \end{aligned} } \\]

It implies

\\[ Z(M+1)>0 \\]

and hence

\\[ W(M+1)>0. \\]

The S14 research preserves this as a conditional quantitative continuation route and supplies an uncompiled proposed Lean handoff for the combined reserve identity.

### **22.2 Bounded validation**

The S14 checkpoint reports independent finite testing over the stated midpoint ranges:

Signed transport assertions

# **187,839**

Midpoints \\(M=3,\ldots,5000\\), selected step sizes

Signed reserve assertions

# **29,987**

Independently reconstructed capacity and slack through \\(M=3000\\)

All 217,826 reported assertions passed.

For one-step witness-count changes, the recorded finite distribution is 2,617 increases, 2,300 decreases, and 81 equal-count transitions.

This is bounded computational confirmation of the identities and transition classifications.

**Source:** [S14 — ESR6, V72, Flicker and Signed Reserve Continuation](https://drive.google.com/file/d/1LGXIdRIJapAFJd_QSLHHf_uYJNdBSvRw/view?utm_source=chatgpt.com).

# **Part V — Topology and modular geometry**

## **23. Complementary carries as an additive cocycle**

The ordinary carry operation has a natural algebraic interpretation.

For nonnegative residues \\(a,b\<d\\), define

\\[ \boxed{ c_d(a,b)=\left\lfloor\frac{a+b}{d}\right\rfloor. } \\]

Then

\\[ a+b=(a+b)\bmod d+d\\,c_d(a,b). \\]

For three residues \\(a,b,c\\), associativity of integer addition gives

\\[ \boxed{ \begin{aligned} &c_d(a,b)+c_d((a+b)\bmod d,c)\\\ &\quad= c_d(b,c)+c_d(a,(b+c)\bmod d). \end{aligned} } \\]

This is the **carry cocycle identity**.

It expresses the fact that the total carry across three modular additions is independent of the order of association.

### **Mathematical significance**

The quotient map

\\[ \mathbb Z\longrightarrow\mathbb Z/d\mathbb Z \\]

forgets the integer quotient while retaining the residue.

Choosing canonical residue representatives introduces the carry function.

The carry cocycle records exactly how the chosen representatives combine under integer addition.

In the complementary MUR geometry, the lower borrow and upper carry are two related manifestations of this structure.

This identity is universal arithmetic and provides a natural proposed algebraic interface for the 5iBER carry layer.

## **24. A p-adic topology for PrimeEX depth**

For each prime \\(p\\), the modular neighborhoods

\\[ a+p^k\mathbb Z \\]

become finer as \\(k\\) increases.

Their completion gives the \\(p\\)-adic integers \\(\mathbb Z_p\\).

The sets

\\[ \boxed{ \\{N:v_p(N)\ge k\\} } \\]

are the prime-power zero neighborhoods.

The exact valuation shell

\\[ \boxed{ \\{N:v_p(N)=k\\} } \\]

is

\\[ p^k\mathbb Z_p\setminus p^{k+1}\mathbb Z_p. \\]

These shells encode the exponent-depth levels represented by PrimeEX.

The complementary relation

\\[ U=E-L \\]

acts as a continuous affine transformation in the \\(p\\)-adic topology.

It maps the modular state of \\(L\\) to the corresponding state of \\(U\\) by

\\[ \boxed{ U\bmod p^k=(E-L)\bmod p^k. } \\]

The deeper the prime-power modulus, the finer the information available about complementary factorization depth.

### **Proposed application**

Define a PrimeEX complementary depth fiber over each physical candidate:

\\[ \boxed{ \mathcal F\_{E,L} = \bigl(v_p(L),v_p(E-L)\bigr)\_{p\in P}. } \\]

As the cutoff set \\(P\\) or prime-power depth increases, these fibers form increasingly refined descriptions of the same physical candidate.

Such a construction could support exact prime-power activation, owner-depth transitions, and Flicker/Lighthouse phase analysis.

## **25. The physical path topology and signed survivor filtration**

At a fixed midpoint, arrange the legal physical radii in order:

\\[ R_0\<R_1<\cdots\<R\_{n-1}. \\]

Join adjacent radii to form a finite path graph.

For each prime-stage cutoff \\(z\\), let \\(S_z\\) be the positions surviving all active primes through \\(z\\).

Then

\\[ \boxed{ S\_{z_1}\supseteq S\_{z_2} \qquad(z_1\le z_2). } \\]

The first-owner slice at stage \\(p\\) is the set removed from this filtration at \\(p\\).

Its cardinality is \\(n_p\\).

The signed stage discrepancy compares this actual removal with the CRT fraction \\(\nu_p/p\\) of the before-stage population.

Thus the physical filtration carries two mathematical quantities at each stage:

\\[ \boxed{ \text{actual survivor count }S_p } \\]

and

\\[ \boxed{ \text{ideal-normalized correction }\Delta_p. } \\]

The exact telescope records their evolution through the ordered stage sequence.

A proposed topological application is to study the connected components of \\(S_z\\), the changing lengths of surviving runs, and how their locations correlate with signed stage discrepancies.

This would combine the project's Exact Species and Flicker research with physical gap geometry.

## **26. Signed discrepancy as a telescoping path quantity**

The stage recurrence can be written as

\\[ S\_{i+1}=f_iS_i-\frac{\Delta_i}{p_i}. \\]

Define the remaining ideal survival product

\\[ F_i=\prod\_{j=i}^{t}f_j, \qquad F\_{t+1}=1. \\]

Multiply the recurrence by \\(F\_{i+1}\\):

\\[ F\_{i+1}S\_{i+1} = F_iS_i - \frac{\Delta_i}{p_i}F\_{i+1}. \\]

Rearranging,

\\[ \boxed{ F_iS_i-F\_{i+1}S\_{i+1} = \frac{\Delta_i}{p_i}F\_{i+1}. } \\]

This is an exact difference of a stage-dependent potential

\\[ \Phi_i=F_iS_i. \\]

Summing across the complete stage path gives

\\[ \boxed{ \Phi_1-\Phi\_{t+1} = \sum_i\frac{\Delta_i}{p_i}F\_{i+1}. } \\]

Since

\\[ \Phi_1=I\_{\rm physical}(M) \\]

and

\\[ \Phi\_{t+1}=G(M), \\]

the cumulative signed discrepancy is exactly the total potential change along the stage path.

This is a useful discrete-calculus interpretation.

In the language of graph cochains, the edge contribution is a discrete difference of the vertex potential \\(\Phi_i\\). The sum telescopes to the boundary difference between the initial and final stages.

The identity is universal for every finite ordered stage system satisfying the recurrence.

# **Part VI — Additional modular rules and extensions**

## **27. PrimeEX complement and shear rules**

The following relations are particularly useful when developing further native adapters.

| Rule                      | Exact arithmetic identity                                     | Application                 |
| ------------------------- | ------------------------------------------------------------- | --------------------------- |
| Complement reflection     | \\(U=E-L\\)                                                   | OMC–MUR mapping             |
| Midpoint coordinates      | \\(L=M-R,\ U=M+R\\)                                           | Physical placement          |
| QR complement             | \\((Q_U,r_U)\\) from the borrow split                         | Complete modular state      |
| Carry conservation        | \\(Q_L+Q_U=2q+c_d-b_d\\)                                      | Quotient correction         |
| Residue conservation      | \\(r_L+r_U=2s+d(b_d-c_d)\\)                                   | Modular complement balance  |
| Prime-power depth         | \\(p^a\mid N\iff N\bmod p^a=0\\)                              | PrimeEX                     |
| Visible anchor depth      | \\(\min(v_p(N),v_p(B))\\)                                     | Factorial/primorial anchors |
| Complement valuation      | \\(v_p(E-L)\ge\min(v_p(E),v_p(L))\\)                          | Exponent transport          |
| Unequal valuation         | \\(v_p(E-L)=\min(v_p(E),v_p(L))\\) when the valuations differ | Exact depth                 |
| Shared endpoint support   | \\(p\mid L,\ p\mid U\iff p\mid L,\ p\mid E\\)                 | Resonance                   |
| Prime-power ray collision | \\(p^a\mid E\\)                                               | Higher-depth MUR            |
| Source-retaining shear    | \\(L'=L,\ U'=U+2k\\)                                          | ESR6                        |
| Product shear             | \\(C'=C+2kL\\)                                                | Parabola/secant             |
| Fixed-target Wave         | \\(L'=L+h,\ U'=U-h\\)                                         | Lighthouse                  |
| Fixed-target product      | \\(C'-C=h(U-L)-h^2\\)                                         | Product geometry            |
| Stage discrepancy         | \\(\Delta_p=pn_p-\nu_pS_p\\)                                  | Signed survival             |
| Stage recurrence          | \\(S\_{\rm after}=f_pS_p-\Delta_p/p\\)                        | Exact telescope             |
| Raw correction            | \\(\Delta_p=\varepsilon_p^{\rm raw}-p(\|O_p\|+\|C_p\|)\\)     | Owner overlap               |
| Final witness count       | \\(G=I\_{\rm physical}-D\_{\rm physical}\\)                   | Goldbach receiver           |

All these identities are universally valid under their displayed integer, prime, carrier, and stage hypotheses.

## **28. Proposed prime-power Flicker formulas**

Consider target advancement at fixed lower source:

\\[ U_k=U+2k. \\]

For a prime power \\(p^a\\), its zero phase is

\\[ \boxed{ p^a\mid U+2k \iff 2k\equiv-U\pmod{p^a}. } \\]

When \\(p\\) is odd, 2 is invertible modulo \\(p^a\\). Therefore,

\\[ \boxed{ k\equiv-U\cdot2^{-1}\pmod{p^a}. } \\]

This is an exact arithmetic progression of target increments at which the advanced upper endpoint acquires at least \\(a\\) factors of \\(p\\).

For \\(p=2\\), the general linear-congruence rule uses

\\[ \gcd(2,2^a)\mid U. \\]

These equations extend the ordinary prime-stage Flicker phase to the full native exponent-depth signature.

A proposed implementation could record the first increment \\(k\\) reaching each prime-power depth and the spacing between successive depth transitions.

## **29. Owner-specific signed discrepancy bounds**

At a physical candidate, let

\\[ \operatorname{ProperSupp}(L) \\]

and

\\[ \operatorname{ProperSupp}(U) \\]

be the sets of active prime stages properly obstructing the respective endpoints.

Then the paired obstruction multiplicity is

\\[ \boxed{ m(R) = |\operatorname{ProperSupp}(L)\cup \operatorname{ProperSupp}(U)|. } \\]

By finite-set inclusion–exclusion,

\\[ \boxed{ m(R) = |\operatorname{ProperSupp}(L)| + |\operatorname{ProperSupp}(U)| - |\operatorname{ProperSupp}(L)\cap \operatorname{ProperSupp}(U)|. } \\]

Every common proper prime divisor divides \\(E\\).

The last term therefore has a direct connection to target resonance and native PrimeEX support.

For a composite endpoint \\(N\\),

\\[ \operatorname{LPF}(N)^2\le N, \\]

so the least-owner stage is always inside the physical square-root certification horizon.

For higher-order species, the native exponent profile supplies independent bounds on the number of possible distinct prime owners.

For example, if the native total exponent depth is \\(d\\), then

\\[ \boxed{ \omega\_{\rm5UP}(N)\le\Omega\_{\rm5UP}(N)=d. } \\]

This supplies owner-depth bounds for finite Bonferroni corrections and physical incidence estimates.

### **Research extension**

A species-sensitive stage discrepancy envelope can be defined using independent upper bounds \\(U_p\\) for \\(n_p\\):

\\[ \boxed{ n_p\le U_p \quad\Longrightarrow\quad \Delta_p\le pU_p-\nu_pS_p. } \\]

When the before-stage count \\(S_p\\) is replaced by an independent lower bound \\(L_p\\), one obtains

\\[ \boxed{ \Delta_p\le pU_p-\nu_pL_p. } \\]

These upper bounds can be inserted into the cumulative signed telescope with its positive stage weights.

This is the direct route from PrimeEX species minima and owner/coset restrictions to certified signed physical survival.

# **Part VII — Verification status**

## **30. Universal arithmetic and native source evidence**

| Theorem or construction                    | Scope                                                | Evidence                                                  |
| ------------------------------------------ | ---------------------------------------------------- | --------------------------------------------------------- |
| Full Euclidean QR reconstruction           | Every natural integer and positive modulus           | Universal arithmetic; inspected Lean source               |
| Complementary quotient borrow              | Every \\(0\le L\le E\\), \\(d>0\\)                   | Universal arithmetic; inspected Lean source               |
| Paired midpoint carry conservation         | Every legal physical pair and modulus                | Universal derived arithmetic                              |
| Prime-power zero/exponent frontier         | Every positive carrier, prime, exponent level        | Universal arithmetic; inspected Lean source               |
| Anchor visibility depth                    | Positive anchor/carrier and stated prime hypotheses  | Inspected Lean source                                     |
| PrimeEX support/exponent reconstruction    | Every \\(N\ge2\\)                                    | Inspected Lean source                                     |
| Complementary \\(p\\)-adic valuation rules | Positive complementary endpoints                     | Universal arithmetic                                      |
| First-owner physical stage recurrence      | Every active stage                                   | Inspected Lean source                                     |
| Signed stage discrepancy recurrence        | Every exact before/new stage population              | Universal arithmetic; native source interface             |
| Weighted signed telescope                  | Every finite ordered active stage inventory          | Universal arithmetic; inspected native source             |
| Modular/physical discrepancy equality      | All source-specified target inputs                   | Inspected Lean theorem                                    |
| Goldbach cardinality/discrepancy identity  | Every \\(M\ge3\\)                                    | Inspected Lean theorem                                    |
| Complete CRT raw-phase cancellation        | Fixed finite population, full compatible phase orbit | Inspected Lean source                                     |
| Signed phase averaging extraction          | Exact hit identity, periodicity, target bridge       | Conditional Lean theorem                                  |
| ESR6 signed witness transport              | \\(M\ge3,\ k\ge0\\) with physical carrier hypotheses | Inspected Lean theorem                                    |
| ESR6 signed species transport              | Source-specified finite predicates and populations   | Inspected Lean theorem                                    |
| S14 signed slack-adjusted reserve          | Exact demand/capacity partitions                     | Universal derived arithmetic; proposed native integration |
| Prime-power Flicker                        | Prime-power congruence and compatible target advance | Universal arithmetic; proposed specialized adapter        |
| Carry cocycle and p-adic fiber topology    | Positive moduli and compatible modular states        | Universal mathematics; proposed 5iBER topology            |

The inspected K07-002 source checkpoint contains 36 theorem declarations across its selected three files. K08-008 reviews 137 theorem proofs across four source files, including PrimeEX realization, bounded depth, QR arithmetic, and signed population transport.

The S05 source audit reports **394,747 passing arithmetic assertions** over its stated finite factorial, CRT, physical-wave, and prime-power test domains.

The S14 source audit reports **217,826 passing assertions** for signed witness and reserve transport over its stated ranges.

The R027 living registry, dated October 29, additionally records a signed squarefree high-divisor correction grouped by least active pivot. Its finite results include 216 primary even targets and 431 cutoffs. That signed-tail construction is a further compatible source/cofactor accounting channel, with its own original physical carrier and distinct counting definitions.

## **31. The all-target mathematical objective**

For the signed stage-discrepancy route, the receiving theorem is

\\[ \boxed{ D\_{\rm physical}(M)\<I\_{\rm physical}(M) \Longrightarrow G(M)>0. } \\]

For the source-retaining target-advance route, the receiving theorem is a sufficiently strong positive gain-versus-loss reserve along the sequence of midpoints.

For the PrimeEX carry route, the next useful mathematical development is a bound that connects:

\\[ \boxed{ \text{PrimeEX owner and depth restrictions} + \text{exact complementary QR carries} + \text{CRT physical placement} } \\]

to

\\[ \boxed{ \text{certified upper bounds on new owner losses}. } \\]

These bounds can then enter the native signed telescope or the ESR6 signed continuation identity.

The all-target strict signed-discrepancy comparison and the all-target sufficient gain/loss reserve remain **active independent quantitative theorem objectives** in the retrieved research records.

The currently established universal identities give the exact arithmetic framework in which those objectives can be expressed and formally verified.

## **32. Final synthesis**

The two subjects fit together through the same physical endpoint population.

PrimeEX supplies the exact factorization depth:

\\[ \boxed{ N=\prod_pp^{v_p(N)}. } \\]

Complementary QR carries supply the exact reflected integer coordinates:

\\[ \boxed{ L+U=2M. } \\]

Prime-power resonance supplies the exact modular overlap condition:

\\[ \boxed{ p^a\mid L,\ p^a\mid U \iff p^a\mid L,\ p^a\mid2M. } \\]

First ownership supplies the exact distinct composite-loss population:

\\[ \boxed{ S\_{\rm after}=S\_{\rm before}-n_p. } \\]

Signed stage discrepancy supplies its ideal-normalized correction:

\\[ \boxed{ \Delta_p=pn_p-\nu_pS_p. } \\]

The complete weighted telescope gives

\\[ \boxed{ G(M)=I\_{\rm physical}(M)-D\_{\rm physical}(M). } \\]

Finally, signed physical continuation links neighboring even targets:

\\[ \boxed{ W(M+k)+L(M,k) = W(M)+G(M,k)+I(M,k). } \\]

These are the essential established arithmetic connections among **PrimeEX, OMC complementary carries, MUR paired ownership, signed stage discrepancy, FiberSpace, and ESR6**.

### **Primary source records**

[S03 — Full Modular/OMC Complement, Borrow and Ordered Cosets](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com)[K08-008 — Native PrimeEX, Exact Depth Coordinates and Signed Continuance](https://drive.google.com/file/d/1BmCr1Pm9uzDGwMZbdy9TNm6ZTWZJqloY/view?utm_source=chatgpt.com)[K07-002 — UnitModular/Physical MUR Signed-Discrepancy Integration](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com)[K09-001 — CRT Phase Cancellation and Signed Averaging](https://drive.google.com/file/d/1o4slnZ27IlNh-DlVi-uxhiQtUOFoqoE1/view?utm_source=chatgpt.com)[Native TrackF_ES_SignedPhysicalContinuance.lean](https://drive.google.com/file/d/1rwD-byt-uvghlrvKHzCtLu3EK479fHUJ/view?utm_source=chatgpt.com)[S14 — Signed Reserve, ESR6, V72 and Flicker](https://drive.google.com/file/d/1LGXIdRIJapAFJd_QSLHHf_uYJNdBSvRw/view?utm_source=chatgpt.com)[Living Goldbach Theorem Registry R027 — October 29, 2026](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com)

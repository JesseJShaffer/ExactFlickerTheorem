# Ordered Coset OMC

5UP · MUR · 5iBER / FiberSpace — Arithmetic, modular rules, topology, geometry, and formal proof status

Ordered Coset OMC organizes the Omega-Modular-Complement construction into exact congruence classes, ordered modular positions, and physical complementary pairs. It connects the Full Modular Signature with additive cosets, Chinese Remainder Theorem (CRT) intersections, reflection symmetry, primorial Waves, and canonical least-prime-factor ownership.

Its central mathematical observation is that every modular obstruction of a Goldbach pair belongs to an explicitly identifiable affine coset. Multiple obstructions become intersections of these cosets. Their placement in actual integer space is recovered through quotient coordinates and physical interval bounds.

The construction has four complementary orderings:

1. Prime-stage order: \\(2,3,5,7,\ldots\\), the sequence in which modular generator constraints are introduced.
2. Residue order: the canonical representatives \\(0,1,\ldots,W-1\\) of a complete modular frame.
3. Physical order: the integer positions \\(jW+a\\), with Wave index \\(j\\) and residue \\(a\\).
4. Ownership order: the least active proper prime divisor, assigning each blocked coordinate to one first obstruction stage.

These orderings give a precise framework for moving between modular combinations, complete CRT populations, physical MUR candidates, and OMC owner counts.

The main sources are the September 21 5iBER affine-coset architecture, the October 19 CRT/overlap review, and the October 23 S03 and S05 source-level reconciliations.

## 1. The mathematical foundation: additive cosets

Fix a positive integer modulus \\(W\\). Consider the finite additive group

\\[ \boxed{G_W=\mathbb Z/W\mathbb Z.} \\]

For any divisor \\(d\mid W\\), let

\\[ \pi_d:G_W\longrightarrow\mathbb Z/d\mathbb Z \\]

be reduction modulo \\(d\\).

Its kernel is

\\[ \boxed{ K_d=\ker(\pi_d) =\\{x\in G_W:x\equiv0\pmod d\\}. } \\]

A congruence condition

\\[ x\equiv a\pmod d \\]

defines the affine coset

\\[ \boxed{a+K_d.} \\]

That is the fundamental object of Ordered Coset OMC.

### 1.1 Coset size

Because \\(d\mid W\\),

\\[ \boxed{|K_d|=\frac Wd.} \\]

Every residue class modulo \\(d\\) therefore contains precisely \\(W/d\\) representatives in a complete frame \\(0\le x\<W\\).

For example, with \\(W=30\\), the class

\\[ x\equiv2\pmod5 \\]

corresponds to

\\[ \\{2,7,12,17,22,27\\} \\]

inside the canonical period.

The class contains exactly

\\[ 30/5=6 \\]

positions.

### 1.2 Why the additive structure is central

In OMC, the fundamental relationship is

\\[ \boxed{L+U=E.} \\]

If a prime \\(p\\) divides \\(L\\), that is an additive congruence:

\\[ L\equiv0\pmod p. \\]

If \\(p\\) divides the complement \\(U=E-L\\), then

\\[ \boxed{L\equiv E\pmod p.} \\]

Thus both endpoint obstructions are affine cosets of the same modular kernel.

The reflection

\\[ L\mapsto E-L \\]

is also an affine transformation of the additive residue group.

The multiplicative unit group provides an additional useful representation of surviving residues, while the additive group gives the natural carrier for complementary pairing, obstruction placement, and mirrored reflection.

Status: Universal exact group and congruence arithmetic for every admissible modulus.

## 2. The Full Modular Signature makes cosets physically ordered

For integer \\(X\ge0\\) and modulus \\(d\ge1\\), define the Euclidean coordinate

\\[ \boxed{ C_d(X)=\bigl(Q_d(X),r_d(X)\bigr), } \\]

where

\\[ Q_d(X)=\left\lfloor\frac Xd\right\rfloor, \qquad r_d(X)=X\bmod d. \\]

Then

\\[ \boxed{ X=dQ_d(X)+r_d(X), \qquad0\le r_d(X)\<d. } \\]

A residue class determines the modular coset. The quotient identifies its actual position among successive copies of that coset.

### 2.1 Absolute ordered-coset coordinates

For a frame \\(W\\), every nonnegative integer has a unique representation

\\[ \boxed{ X=jW+a, \qquad j\ge0,\quad0\le a\<W. } \\]

Here:

- \\(a\\) is its canonical residue representative;
- \\(j\\) is its absolute Wave/block index;
- \\((j,a)\\) is its ordered modular address.

The physical ordering is lexicographic:

\\[ (j,a)<(j',a') \\]

when \\(j\<j'\\), or when \\(j=j'\\) and \\(a\<a'\\).

For example, the residue class \\(a=11\\) modulo 30 gives the progression

\\[ 11,\ 41,\ 71,\ 101,\ 131,\ldots \\]

with addresses

\\[ (0,11),(1,11),(2,11),(3,11),(4,11),\ldots \\]

and constant residue 11.

### 2.2 Quotient Shear

Under a signed displacement \\(h\\), with the resulting integer in the declared domain,

\\[ \boxed{ \begin{aligned} Q_d(X+h) &=Q_d(X)+ \left\lfloor\frac{r_d(X)+h}{d}\right\rfloor,\\\ r_d(X+h) &=(r_d(X)+h)\bmod d. \end{aligned} } \\]

These identities give the exact quotient carry and phase shift.

For \\(h=W\\) and \\(d\mid W\\),

\\[ \boxed{ r_d(X+W)=r_d(X) } \\]

and

\\[ \boxed{ Q_d(X+W)=Q_d(X)+\frac Wd. } \\]

Thus an Ordered Coset combines a repeating residue phase with a strictly advancing integer position.

### 2.3 The historical OMC forward-defect coordinate

The September OMC work also uses

\\[ \boxed{ D_d(X)=(d-r_d(X))\bmod d. } \\]

This measures the shortest nonnegative forward distance to a multiple of \\(d\\).

Its zero condition is

\\[ \boxed{ D_d(X)=0\iff d\mid X. } \\]

The original OMC coordinate

\\[ (Q_d(X),D_d(X)) \\]

and the native quotient/remainder coordinate describe the same zero-fiber incidence in complementary phase conventions.

The October 23 S03 source review identified these as two compatible presentations of the historical modular geometry.

## 3. The two mirrored OMC cosets

Fix an even target

\\[ E=2M. \\]

The physical MUR endpoints are

\\[ \boxed{ L=M-R,\qquad U=M+R. } \\]

At prime modulus \\(p\\), the lower endpoint is divisible by \\(p\\) when

\\[ p\mid M-R, \\]

equivalently,

\\[ \boxed{R\equiv M\pmod p.} \\]

The upper endpoint is divisible by \\(p\\) when

\\[ p\mid M+R, \\]

equivalently,

\\[ \boxed{R\equiv-M\pmod p.} \\]

Inside \\(G_W\\), assuming \\(p\mid W\\), define

\\[ \boxed{ \mathcal B_p(M) =(M+K_p)\cup(-M+K_p). } \\]

This is the stage-\\(p\\) raw paired obstruction set.

### 3.1 The reflection-orbit theorem

The map

\\[ \sigma(R)=-R \\]

is an involution on the residue group:

\\[ \boxed{\sigma^2(R)=R.} \\]

The two forbidden residue classes at stage \\(p\\) form the reflection orbit

\\[ \boxed{ \operatorname{Orb}\_p(M)=\\{M,-M\\}\pmod p. } \\]

Its cardinality is

\\[ \boxed{ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} } \\]

The two cosets coincide precisely when

\\[ \boxed{p\mid2M.} \\]

For odd \\(p\\), this is equivalent to \\(p\mid M\\).

This is an exact universal relationship between the even target's divisibility, the reflected MUR geometry, and the number of distinct modular obstruction classes.

### 3.2 Locked and split cosets

The historical Wave/PDM terminology describes these two states as:

- Locked: \\(p\mid E\\), so both endpoints have the same \\(p\\)-divisibility phase.
- Split: \\(p\nmid E\\), so the lower and upper divisibility conditions occupy two different phase classes.

The exact number of raw allowed residues modulo \\(p\\) is

\\[ \boxed{ p-\nu_p(E). } \\]

These rules apply to every prime stage and every even target.

## 4. Simultaneous obstruction cosets and CRT

Let

\\[ W=\prod\_{p\in S}p \\]

for a finite set \\(S\\) of distinct primes.

For a subset \\(J\subseteq S\\) and sign assignment

\\[ \varepsilon:J\to\\{-1,+1\\}, \\]

define the simultaneous obstruction cell

\\[ \boxed{ \mathcal C\_{J,\varepsilon}(M)= \left\\{ R\in G_W: R\equiv\varepsilon(p)M\pmod p \text{ for every }p\in J \right\\}. } \\]

CRT gives a unique residue class modulo

\\[ d_J=\prod\_{p\in J}p. \\]

Consequently, the corresponding complete-frame cell is an affine coset of

\\[ K_J=\bigcap\_{p\in J}K_p. \\]

Its cardinality is

\\[ \boxed{ |\mathcal C\_{J,\varepsilon}(M)| =\frac{W}{d_J}. } \\]

This holds for every specified sign assignment, with duplicate residue descriptions identified when mirrored phases coincide.

### 4.1 Example of a mixed obstruction cell

Take

\\[ E=100,\quad M=50,\quad W=30. \\]

Suppose the lower endpoint is divisible by 3, and the upper endpoint is divisible by 5.

In the lower-endpoint coordinate, the conditions are

\\[ L\equiv0\pmod3, \\]

\\[ L\equiv100\equiv0\pmod5. \\]

Thus

\\[ \boxed{L\equiv0\pmod{15}.} \\]

Inside one complete period modulo 30, the cell contains

\\[ \boxed{\\{0,15\\}.} \\]

The CRT count is exactly

\\[ 30/(3\cdot5)=2. \\]

The physical odd-endpoint condition retains the position 15 among these two residues, provided its absolute position belongs to the selected physical interval.

This illustrates how an abstract CRT intersection becomes a particular physical obstruction population after parity and interval placement.

## 5. The complete Ordered Coset survivor population

For a finite prime-generator set \\(S\\) and squarefree modulus

\\[ W=\prod\_{p\in S}p, \\]

the raw paired-acceptable Ordered Coset is

\\[ \boxed{ \mathcal A_W(E)= \\{a\in[0,W): \gcd(a,W)=1,\ \gcd(E-a,W)=1\\}. } \\]

At each prime \\(p\mid W\\), the forbidden residue set is

\\[ \\{0,E\bmod p\\}. \\]

Its size is \\(\nu_p(E)\\).

CRT provides a bijection

\\[ \mathbb Z/W\mathbb Z \cong\prod\_{p\mid W}\mathbb Z/p\mathbb Z. \\]

Under this bijection, the paired-acceptable population is the product of the local allowed sets. Hence

\\[ \boxed{ |\mathcal A_W(E)| = \prod\_{p\mid W}\left(p-\nu_p(E)\right). } \\]

This is the fundamental Ordered Coset OMC population theorem.

It holds for all even targets and all finite squarefree prime-generator products.

### 5.1 The normalized local density

The fraction of one complete modular frame occupied by paired-acceptable residues is

\\[ \boxed{ \delta_W(E) = \frac{|\mathcal A_W(E)|}{W} = \prod\_{p\mid W} \left(1-\frac{\nu_p(E)}p\right). } \\]

For an odd prime \\(p\\), its factor is

\\[ \begin{cases} 1-\frac1p,&p\mid E,\\\\[2pt] 1-\frac2p,&p\nmid E. \end{cases} \\]

For \\(p=2\\) and even \\(E\\), the factor is \\(1/2\\), selecting odd endpoint positions.

The density is an exact finite-period proportion for the specified prime-generator family.

### 5.2 Recursive prime-stage refinement

Suppose the next prime is \\(q\\), with \\(q\nmid W\\).

Every existing acceptable residue has exactly \\(q\\) lifts into the new complete frame modulo \\(qW\\).

Of those lifts, exactly

\\[ q-\nu_q(E) \\]

remain acceptable at the new prime stage.

Therefore

\\[ \boxed{ |\mathcal A\_{qW}(E)| = \bigl(q-\nu_q(E)\bigr)|\mathcal A_W(E)|. } \\]

This is an exact recursion for arbitrary prime-stage depth.

### 5.3 Worked complete frame: \\(E=100\\), \\(W=30\\)

Choose

\\[ E=100,\qquad M=50,\qquad W=2\cdot3\cdot5=30. \\]

The local forbidden-class counts are:

| Prime | \\(E\bmod p\\) | Forbidden residues | Allowed count |
| ----- | -------------- | ------------------ | ------------- |
| 2     | 0              | \\(\\{0\\}\\)      | 1             |
| 3     | 1              | \\(\\{0,1\\}\\)    | 1             |
| 5     | 0              | \\(\\{0\\}\\)      | 4             |

Thus

\\[ |\mathcal A\_{30}(100)| = 1\cdot1\cdot4=4. \\]

The exact ordered representatives are

\\[ \boxed{ \mathcal A\_{30}(100)=\\{11,17,23,29\\}. } \\]

Their reflected residues are:

| Lower residue \\(a\\) | Complement \\(100-a\bmod30\\) |
| --------------------- | ----------------------------- |
| 11                    | 29                            |
| 17                    | 23                            |
| 23                    | 17                            |
| 29                    | 11                            |

This displays two reflection orbits:

\\[ \boxed{\\{11,29\\},\qquad\\{17,23\\}.} \\]

The complete residue frame and its reflection symmetry are exactly determined.

## 6. Ordered Cosets and physical MUR placement

A complete modular period contains all representatives of the selected residue system. The physical Goldbach carrier selects actual absolute integers from those classes.

Let

\\[ L=jW+a,\qquad0\le a\<W. \\]

Then

\\[ \boxed{ U=E-jW-a. } \\]

For a canonical MUR lower endpoint, require

\\[ \boxed{ 3\le L\le M, \qquad L\equiv1\pmod2. } \\]

The physical radius is

\\[ \boxed{ R=M-L. } \\]

Consequently

\\[ \boxed{ L=M-R,\quad U=M+R, } \\]

and

\\[ \boxed{ LU=M^2-R^2. } \\]

These identities provide an exact bijection between legal lower-endpoint positions and the physical MUR radius space.

### 6.1 The exact coset interval-counting formula

For an integer interval \\([A,B]\\), with \\(0\le A\le B\\), modulus \\(W>0\\), and canonical residue \\(a\\), define

\\[ N\_{W,a}([A,B]) = \\#\\{X\in[A,B]:X\equiv a\pmod W\\}. \\]

Then

\\[ \boxed{ N\_{W,a}([A,B]) = \left\lfloor\frac{B-a}{W}\right\rfloor - \left\lfloor\frac{A-1-a}{W}\right\rfloor. } \\]

This formula applies to every valid finite interval, including intervals shorter than the modulus and intervals crossing multiple Wave boundaries.

For the Goldbach lower-half interval \\([3,M]\\),

\\[ \boxed{ N\_{\mathrm{raw}}(E,W) = \sum\_{a\in\mathcal A_W(E)} N\_{W,a}([3,M]) } \\]

when the parity modulus 2 is incorporated into \\(W\\).

### 6.2 Complete blocks plus physical remainder

If the physical interval contains \\(b\\) complete periods and a partial final interval, then

\\[ \boxed{ N\_{\mathrm{raw}} = b|\mathcal A_W(E)|+ N\_{\mathrm{remainder}}. } \\]

The remainder count is obtained by summing the exact ordered residue membership over the partial period.

The October 23 source review identifies the native implementation of this calculation in `TrackA_ExactPlacedPrefix_v0_2_1`, including `exactPlacedCount_eq_placedReserve`, `exactPlacedCount_add`, and `exactPlacedCount_anchor_independent`.

### 6.3 Prime-self correction

A raw residue filter excludes positions divisible by a processed generator prime.

For a prime endpoint \\(L=p\\), the relation \\(p\mid L\\) is its terminal self-coordinate.

Its proper-composite obstruction test is instead

\\[ \boxed{ p\mid L,\qquad p\<L. } \\]

For a composite with least prime factor \\(p\\), the corresponding square-frontier condition is

\\[ \boxed{p^2\le L.} \\]

The proper Prefix set therefore admits the qualifying prime-self positions in addition to the raw CRT survivors.

The source records the exact disjoint correction formula

\\[ \boxed{ N\_{\mathrm{proper}} = N\_{\mathrm{raw}}+ N\_{\mathrm{source\ rescue}}. } \\]

This makes the ordered-coset count compatible with the physical prime and composite classification.

## 7. The quotient-aware complement and borrow rule

The Full Modular Signature records more than a residue class. Its quotient allows an exact arithmetic translation of complementary endpoints.

Fix modulus \\(d>0\\), and suppose

\\[ E=dQ+s, \qquad L=dA+r, \\]

where

\\[ 0\le s,r\<d,\qquad0\le L\le E. \\]

Let \\(U=E-L\\).

If \\(r\le s\\), then

\\[ \boxed{ C_d(U)=(Q-A,s-r). } \\]

If \\(r>s\\), then one modulus unit is borrowed:

\\[ \boxed{ C_d(U)=(Q-A-1,s+d-r). } \\]

These formulas are exact.

The reviewed Lean source identifies `signature_complement_noBorrow`, `signature_complement_borrow`, and `qrSubBorrow_encoded` as the corresponding implementations.

### 7.1 Example: a reflected fixed residue with different quotient

Take

\\[ E=68,\qquad d=30,\qquad L=19. \\]

Then

\\[ E=2\cdot30+8, \\]

so

\\[ Q=2,\quad s=8. \\]

Also,

\\[ L=0\cdot30+19, \\]

so

\\[ A=0,\quad r=19. \\]

Since \\(r>s\\), the borrowing branch gives

\\[ \begin{aligned} C\_{30}(U) &=(2-0-1,\ 8+30-19)\\\ &=(1,19). \end{aligned} \\]

Thus

\\[ \boxed{ U=49=1\cdot30+19. } \\]

The two endpoints have the same residue modulo 30:

\\[ L\equiv U\equiv19\pmod{30}. \\]

Their quotients differ.

This example is valuable because the modular reflection class is fixed, while the actual physical endpoints are 19 and 49. The physical diagonal condition remains the exact integer equation \\(L=U=M\\).

### 7.2 Complementary collision identities

For any positive modulus \\(d\\),

\\[ \boxed{ d\mid(E-L)\iff E\equiv L\pmod d. } \\]

The complementary residues satisfy

\\[ \boxed{ (L\bmod d)+(U\bmod d)\equiv E\pmod d. } \\]

The full quotient/residue addition includes the carry:

\\[ \boxed{ Q_d(E)= Q_d(L)+Q_d(U) + \left\lfloor \frac{r_d(L)+r_d(U)}d \right\rfloor. } \\]

For reflected endpoints, the greatest-common-divisor identities are

\\[ \boxed{ \gcd(L,U)=\gcd(L,E)=\gcd(U,E). } \\]

All these rules are universal arithmetic identities.

## 8. Ordered CRT intersections and overlap accounting

The prime-stage obstruction sets overlap because a candidate can be divisible by several different prime generators across its endpoints.

Ordered Coset OMC makes those overlaps explicit.

For a physical candidate radius \\(R\\), define the raw proper-prime stage family

\\[ \boxed{ B_p(M)= \left\\{ R\in\mathcal R_M: \bigl(p\mid L_R\land p\<L_R\bigr) \ \lor\ \bigl(p\mid U_R\land p\<U_R\bigr) \right\\}. } \\]

Here

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\}. \\]

A simultaneous strike at distinct primes \\(p,q\\) lies in

\\[ B_p(M)\cap B_q(M). \\]

### 8.1 The four signed pair branches

Ignoring the proper-divisor and physical clipping filters momentarily, the raw pair intersection consists of four signed CRT branches:

\\[ (+M,+M),\quad(+M,-M),\quad(-M,+M),\quad(-M,-M) \\]

modulo \\((p,q)\\).

Each branch is a single residue class modulo \\(pq\\).

For distinct primes, the number of distinct branches is

\\[ \boxed{\nu_p(E)\nu_q(E).} \\]

Every branch has exactly \\(W/(pq)\\) representatives inside a complete \\(W\\)-period when \\(pq\mid W\\).

Thus the complete raw pair-intersection cardinality is

\\[ \boxed{ \frac{W}{pq}\nu_p(E)\nu_q(E). } \\]

The actual physical intersection is its subset satisfying radius bounds, parity, and properness.

### 8.2 Triple and higher intersections

For a set \\(J\\) of distinct prime stages,

\\[ \boxed{ \left|\bigcap\_{p\in J}\mathcal B_p^{\mathrm{raw}}\right| = \frac{W}{\prod\_{p\in J}p} \prod\_{p\in J}\nu_p(E) } \\]

inside a complete squarefree CRT period containing every stage in \\(J\\).

This is an exact formula for every finite intersection order.

In a clipped physical interval, the count is obtained by summing the interval counts of the distinct CRT branches.

### 8.3 General interval upper bounds

For a residue class modulo \\(D\\), an interval of \\(N\\) consecutive integer positions contains at most

\\[ \boxed{ \left\lfloor\frac ND\right\rfloor+1 } \\]

members of that class.

Therefore, for a set \\(J\\) of distinct prime stages, the raw intersection has the universal upper bound

\\[ \boxed{ \left| \bigcap\_{p\in J}\mathcal B_p^{\mathrm{raw}} \cap I \right| \le \left(\prod\_{p\in J}\nu_p(E)\right) \left( \left\lfloor\frac{|I|}{\prod\_{p\in J}p}\right\rfloor+1 \right). } \\]

The October 19 K09-002 research develops corresponding pair and triple bounds on the actual midpoint-radius carrier, retaining its native interval conventions.

For example, its real-valued pair envelope is

\\[ \boxed{ |B_p\cap B_q| \le 4\left(\frac{M-2}{pq}+1\right) } \\]

under the reviewed physical and primality hypotheses.

The triple envelope replaces the coefficient 4 with the exact collision-sensitive factor

\\[ \nu_p(E)\nu_q(E)\nu_r(E). \\]

### 8.4 First-owner order

The prime-stage ordering turns overlapping raw obstruction cells into a disjoint family.

For ordered generator primes, define

\\[ \boxed{ F_p=B_p\setminus\bigcup\_{q\<p}B_q. } \\]

Each blocked radius is assigned to its least active proper-obstruction stage.

Then

\\[ \boxed{ \bigcup_p B_p=\bigsqcup_pF_p. } \\]

Therefore

\\[ \boxed{ \left|\bigcup_pB_p\right| = \sum_p|F_p|. } \\]

This is exact first-owner conservation.

For a single composite complement, the first-owner label is its LPF. For a physical pair, the first obstruction stage is the least prime producing a proper obstruction on either endpoint.

## 9. Ordered Cosets and Bonferroni intersection sums

The October 19 K09-002 work formally develops fourth- and fifth-order Bonferroni accounting over finite obstruction families.

Let \\(S\\) be a finite candidate set, and let \\(B_p\subseteq S\\) be its obstruction layers.

For a candidate \\(R\\), define its obstruction multiplicity

\\[ \boxed{ m(R)=\\#\\{p:R\in B_p\\}. } \\]

For a positive integer \\(k\\), let

\\[ \boxed{ I_k= \sum\_{\substack{J\subseteq\mathcal P\\\\|J|=k}} \left|\bigcap\_{p\in J}B_p\right|. } \\]

By finite incidence counting,

\\[ \boxed{ I_k=\sum\_{R\in\bigcup_pB_p}\binom{m(R)}k. } \\]

This is an exact identity for every finite family and every \\(k\\).

### 9.1 Fourth- and fifth-order bounds

Define signed integer sums

\\[ T_4=I_1-I_2+I_3-I_4 \\]

and

\\[ T_5=I_1-I_2+I_3-I_4+I_5. \\]

Then

\\[ \boxed{ T_4\le\left|\bigcup_pB_p\right|\le T_5. } \\]

The fifth-order residual has the exact expression

\\[ \boxed{ T_5-\left|\bigcup_pB_p\right| = \sum\_{\substack{R\\\m(R)>0}} \binom{m(R)-1}{5}. } \\]

The sum is over the blocked candidates.

This gives the precise role of high-order repeated obstruction intersections in the OMC Anti-Shield and species/owner ledgers.

### 9.2 Owner-ordered nested correction

Suppose a blocked candidate has multiplicity \\(m\ge1\\) and least owner \\(r\\).

Its later-obstruction count is \\(m-1\\).

Pascal's identity gives

\\[ \boxed{ \binom m2 = (m-1)+\binom{m-1}{2}. } \\]

The terms have direct owner interpretations:

- \\(m-1\\) counts obstruction pairs containing the least owner;
- \\(\binom{m-1}{2}\\) counts pairs of later obstructions, each forming a nested triple with the least owner.

Summing this identity over the canonical owner slices yields the source's exact pair-minus-nested correction:

\\[ \boxed{ \mathcal T=\mathcal Q+\mathcal N, } \\]

where \\(\mathcal T\\) is complete pair multiplicity, \\(\mathcal Q\\) is owner-first prior-overlap multiplicity, and \\(\mathcal N\\) is the nested least-owner correction count.

This is important because Ordered Cosets can classify all raw CRT intersections, while canonical ownership determines how those intersections are credited to the physical obstruction ledger.

Source: [K09-002 — Local CRT, Bonferroni, Affine Intersections, and Exact Overlap Ledgers](https://drive.google.com/file/d/1E6eI8kzXmo_alNk2SxDtPWc_y9v0u-UZ/view?utm_source=chatgpt.com).

## 10. Prime-power Ordered Cosets and the complete modular rules

The first-power CRT construction extends naturally to prime powers and arbitrary composite moduli.

### 10.1 Prime-power cosets

For a prime \\(p\\) and exponent \\(a\ge1\\), define

\\[ \boxed{ K\_{p^a} = \\{x\in\mathbb Z/W\mathbb Z: x\equiv0\pmod{p^a}\\}, } \\]

when \\(p^a\mid W\\).

The condition

\\[ p^a\mid X \\]

defines a prime-power zero coset.

For an OMC complement \\(U=E-L\\),

\\[ \boxed{ p^a\mid U \iff L\equiv E\pmod{p^a}. } \\]

For MUR radius \\(R\\),

\\[ \boxed{ \begin{aligned} p^a\mid L&\iff R\equiv M\pmod{p^a},\\\ p^a\mid U&\iff R\equiv-M\pmod{p^a}. \end{aligned} } \\]

The two prime-power shadows coincide precisely when

\\[ \boxed{p^a\mid2M.} \\]

This is the prime-power generalization of the original reflection-collision law.

### 10.2 Exact exponent depth

For \\(X>0\\),

\\[ \boxed{ v_p(X)=a \iff p^a\mid X\ \land\ p^{a+1}\nmid X. } \\]

Thus the exact-depth layer is

\\[ \boxed{ \mathcal Z\_{p^a}\setminus\mathcal Z\_{p^{a+1}}. } \\]

This creates a nested hierarchy of Ordered Coset strata:

\\[ \mathcal Z_p\supseteq\mathcal Z\_{p^2} \supseteq\mathcal Z\_{p^3}\supseteq\cdots. \\]

For each finite exponent profile, the corresponding Exact Species is described by intersections of these depth conditions over its supported prime bases.

### 10.3 Generalized CRT compatibility

For arbitrary positive moduli \\(d_1,d_2\\), consider

\\[ X\equiv a_1\pmod{d_1}, \qquad X\equiv a_2\pmod{d_2}. \\]

The system is compatible exactly when

\\[ \boxed{ \gcd(d_1,d_2)\mid(a_1-a_2). } \\]

A compatible system defines one class modulo

\\[ \boxed{\operatorname{lcm}(d_1,d_2).} \\]

This is the general OMC rule for combining prime-power, factorial, or composite-modulus conditions.

The paired endpoint specialization is

\\[ L\equiv0\pmod{d_L}, \qquad L\equiv E\pmod{d_U}, \\]

with compatibility condition

\\[ \boxed{ \gcd(d_L,d_U)\mid E. } \\]

### 10.4 Arbitrary anchor and quotient-index congruence

For an affine Wave

\\[ X_j=jW+a, \\]

consider

\\[ d\mid X_j. \\]

Let \\(g=\gcd(W,d)\\).

The congruence has a solution precisely when \\(g\mid a\\). When compatible, its quotient indices form one residue class modulo \\(d/g\\).

For the coprime case, this simplifies to

\\[ \boxed{ j\equiv-aW^{-1}\pmod d. } \\]

For a complementary pair, the two quotient-index phases become

\\[ \boxed{ \alpha_d(a)=-aW^{-1}, \qquad \beta_d(a)=(E-a)W^{-1}\pmod d. } \\]

This is the universal quotient-orbit relationship used in the Primorial / Wave OMC work.

## 11. Ordered Coset Rays, quotient bands, and Wave transport

The Ordered Coset formalism also connects directly to the original 5UP Rays and Shears.

### 11.1 Canonical Ray

For modulus \\(W\\) and residue \\(a\\), define

\\[ \boxed{ \mathcal L\_{W,a}=\\{jW+a:j\ge0\\}. } \\]

It is an ordered arithmetic progression.

Every modulus \\(d\mid W\\) retains the same residue phase along the entire Ray:

\\[ \boxed{ (jW+a)\bmod d=a\bmod d. } \\]

The quotient changes by

\\[ \boxed{ Q_d((j+1)W+a)-Q_d(jW+a)=W/d. } \\]

Thus the Ray is a phase-preserving progression with an exact quotient Shear.

### 11.2 The next-prime interference rule

For a new prime \\(q\nmid W\\), each old residue Ray has two paired strike phases:

\\[ \boxed{ \alpha_q(a)=-aW^{-1}\pmod q, } \\]

\\[ \boxed{ \beta_q(a)=(E-a)W^{-1}\pmod q. } \\]

The two phases coincide when \\(q\mid E\\).

Therefore every complete \\(q\\)-index orbit contains exactly

\\[ \boxed{ q-\nu_q(E) } \\]

new-prime-clear paired placements.

This rule remains true at arbitrarily large prime stages.

### 11.3 Quotient bands

Fix \\(N>0\\). The positive moduli with a specified quotient \\(q\ge1\\) form the band

\\[ \boxed{ B_q(N)= \left\\{ d: \left\lfloor\frac N{q+1}\right\rfloor \<d\le \left\lfloor\frac Nq\right\rfloor \right\\}. } \\]

Its cardinality is

\\[ \boxed{ |B_q(N)| = \left\lfloor\frac Nq\right\rfloor - \left\lfloor\frac N{q+1}\right\rfloor. } \\]

For a modulus \\(m\le\sqrt N\\), writing

\\[ N=mq+r,\quad0\le r\<m, \\]

gives the reciprocal quotient coordinates

\\[ \boxed{ C_m(N)=(q,r),\qquad C_q(N)=(m,r). } \\]

This exact reciprocity relates the lower-modulus rail to the higher quotient/cofactor rail.

It is especially useful when a zero residue identifies an exact divisor pair.

### 11.4 Diagonal modular Shear

The historical Lighthouse work also studies the diagonal movement

\\[ (X,m)\mapsto(X+1,m+1). \\]

Writing

\\[ X=Qm+r, \\]

gives

\\[ X+1=Q(m+1)+r-(Q-1). \\]

Within a fixed quotient band, the residual displacement is

\\[ \boxed{ \Delta r=-(Q-1), } \\]

with the usual canonical normalization at quotient-band boundaries.

This relates Ordered Coset geometry to the diagonal modular fibers in the Full Modular Signature.

## 12. Ordered Coset OMC as topology

The arithmetic construction supports several explicit topological realizations.

### 12.1 Finite quotient-space topology

For each modulus \\(W\\), the finite residue ring

\\[ G_W=\mathbb Z/W\mathbb Z \\]

has its natural finite discrete topology.

Every congruence coset is a clopen subset.

The paired obstruction family

\\[ (M+K_p)\cup(-M+K_p) \\]

and its complement are therefore clopen.

CRT identifies this space with a finite product of local residue spaces.

This makes the modular stage, intersection, and survivor operations exact finite topological operations.

### 12.2 Reflection-orbit topology

The map

\\[ \boxed{\rho_E(x)=E-x} \\]

is a homeomorphism of \\(G_W\\), and

\\[ \boxed{\rho_E^2=\mathrm{id}.} \\]

Every residue belongs to either a one-element or two-element reflection orbit.

The fixed-point condition is

\\[ \boxed{2x\equiv E\pmod W.} \\]

The number of solutions is governed by the standard linear congruence rule:

\\[ \\#\\{x:2x\equiv E\pmod W\\} = \begin{cases} \gcd(2,W),&\gcd(2,W)\mid E,\\\ 0,&\text{otherwise}. \end{cases} \\]

For even \\(E\\) and even primorial \\(W\\), this gives two fixed residue classes in the full ring.

The paired-acceptable set retains whichever of those classes satisfy the selected prime constraints.

This gives a topological interpretation of mirrored modular phases, including the fixed-point classes that arise away from the physical integer diagonal.

### 12.3 The coset-refinement partial order

A second topology can be built from the containment relations of modular cosets.

For example,

\\[ a+p^2\mathbb Z \subseteq a+p\mathbb Z. \\]

More generally, a residue condition modulo \\(d_2\\) refines one modulo \\(d_1\\) whenever \\(d_1\mid d_2\\).

The finite congruence-cylinder system is therefore partially ordered by refinement.

An Alexandrov topology can be assigned to this poset, with either refinement direction chosen explicitly.

This organizes:

- successive prime-generator activation;
- higher prime-power depth;
- intersection of obstruction constraints;
- owner-specific residue restrictions.

### 12.4 The primorial inverse limit

The sequence

\\[ W_1\mid W_2\mid W_3\mid\cdots \\]

gives natural reduction maps

\\[ \mathbb Z/W\_{n+1}\mathbb Z \longrightarrow \mathbb Z/W_n\mathbb Z. \\]

Its inverse limit is

\\[ \boxed{ \varprojlim_n\mathbb Z/W_n\mathbb Z \cong \prod\_{p\in\mathbb P}\mathbb Z/p\mathbb Z. } \\]

For a fixed even \\(E\\), the compatible paired-acceptable coordinates form the closed product subspace

\\[ \boxed{ \mathcal A\_\infty(E)= \prod\_{p\in\mathbb P} \left( \mathbb Z/p\mathbb Z\setminus\\{0,E\bmod p\\} \right). } \\]

Each factor is finite and nonempty for even \\(E\\). The full product is compact and totally disconnected.

There is also a useful exact measure statement. Under the natural product probability measure, its measure is the limit of finite-stage densities:

\\[ \mu(\mathcal A\_\infty(E)) = \lim\_{n\to\infty} \prod\_{p\mid W_n} \left(1-\frac{\nu_p(E)}p\right) =0. \\]

The final equality follows from the divergence of \\(\sum\_{p}1/p\\) and the fact that all but finitely many prime stages have \\(\nu_p(E)=2\\).

This provides an infinite-dimensional topological representation of compatible modular residue assignments.

Actual physical Goldbach candidates are obtained by imposing the bounded integer carrier, endpoint requirements, and proper-prime conditions.

### 12.5 Full prime-power topology

When all moduli \\(p^a\\) are incorporated, the corresponding inverse-limit structure is the usual profinite integer space

\\[ \boxed{ \widehat{\mathbb Z} \cong \prod_p\mathbb Z_p. } \\]

Each \\(p\\)-adic factor retains the complete hierarchy of prime-power congruences.

The Exact Species of an actual integer can be recovered through its prime-adic valuations

\\[ \bigl(v_p(n)\bigr)\_p. \\]

Thus the full prime-power Ordered Coset space can be related to Exact Species through the valuation map.

### 12.6 Intersection topology and the nerve of obstruction families

Fix the finite collection of proper obstruction sets

\\[ \\{B_p(M)\\}\_{p\in S}. \\]

An abstract simplicial complex can be formed by declaring a finite stage subset \\(J\subseteq S\\) to be a simplex when

\\[ \boxed{ \bigcap\_{p\in J}B_p(M)\ne\varnothing. } \\]

This is the nerve of the obstruction family.

Its vertices represent active prime stages, its edges represent pairwise overlap, and its higher simplices represent simultaneous multi-prime obstruction.

The Ordered CRT intersection calculations supply an exact arithmetic method for determining which simplices occur.

The first-owner ledger then assigns actual physical candidates to the earliest stage while retaining the complete incidence complex.

This is a useful additional topology for investigating obstruction multiplicity, Anti-Shield coverage, and overlap cancellations.

## 13. The Omega-Modular-Complement specialization

The original OMC research uses a source-prime/complement fiber.

For even \\(E=2M\\), choose an explicitly defined prime-source set \\(P_E\\).

For \\(s\in P_E\\), define

\\[ \boxed{c_E(s)=E-s.} \\]

Its obstruction-owner set is

\\[ \boxed{ O_E(s)= \\{p\text{ prime}: p^2\le E-s,\ p\mid E-s\\}. } \\]

The modular bridge is

\\[ \boxed{ p\mid(E-s) \iff s\equiv E\pmod p. } \\]

Thus the source-prime population is intersected with affine cosets of the form

\\[ \boxed{ E+p\mathbb Z. } \\]

### 13.1 Species and owner refinements

For a composite complement, define its canonical owner

\\[ q=\operatorname{LPF}(E-s). \\]

The source population with owner \\(q\\) is

\\[ \boxed{ H_q(E)= \\{s\in P_E: E-s\text{ composite},\ \operatorname{LPF}(E-s)=q\\}. } \\]

For a strict off-diagonal prime-source convention, the exact conservation equation is

\\[ \boxed{ K(E)=G(E)+\sum_q|H_q(E)|. } \\]

If \\(M\\) is an odd prime, the diagonal \\(M+M\\) contributes one additional Goldbach pair.

The exact species of each complement further refines the owner cell into its exponent-profile components.

### 13.2 Perfect Anti-Shield coverage

Let

\\[ A_q(E)= \\{s\in P_E: q^2\le E-s,\ s\equiv E\pmod q\\}. \\]

The complete proper obstruction set is

\\[ \boxed{ A(E)=\bigcup_qA_q(E). } \\]

Under the strict off-diagonal convention, the witness count including the diagonal is

\\[ \boxed{ G\_{\mathrm{total}}(E) = D(E)+K(E)-|A(E)|, } \\]

where

\\[ D(E)=\mathbf1\_{\operatorname{Prime}(M)} \\]

for \\(E\ge6\\).

The Perfect Anti-Shield saturation state is

\\[ \boxed{ D(E)=0,\qquad A(E)=P_E. } \\]

This is the exact all-blocked countercase formulation.

Ordered Coset OMC expresses each member of \\(A(E)\\) through one or more affine congruence cells, then applies first ownership to count its actual physical occupation once.

### 13.3 Full proper-divisor horizon

Every composite \\(n\ge4\\) has a prime factor \\(p\le\sqrt n\\).

The largest endpoint in the physical odd-pair shell is \\(E-3\\).

Consequently, processing all prime stages through

\\[ \boxed{ p\le\left\lfloor\sqrt{E-3}\right\rfloor } \\]

and applying the proper-divisor guard gives a complete composite classification of both endpoints.

After this complete horizon, the physically placed, properly cleared Ordered Coset population is exactly the Goldbach prime–prime witness population.

This is a universal conditional prime-certification theorem with an explicit finite divisor horizon at every target.

## 14. Other applications of Ordered Coset OMC

### 14.1 Twin primes and fixed-gap prime pairs

For a fixed even gap \\(h\\), study the pair

\\[ x,\qquad x+h. \\]

At prime modulus \\(p\\), the two forbidden classes are

\\[ x\equiv0,\qquad x\equiv-h\pmod p. \\]

Their number of distinct classes is

\\[ \boxed{ \nu_p(h)= \begin{cases} 1,&p\mid h,\\\ 2,&p\nmid h. \end{cases} } \\]

Thus the complete paired-acceptable population modulo squarefree \\(W\\) has cardinality

\\[ \boxed{ \prod\_{p\mid W}(p-\nu_p(h)). } \\]

The same ordered-coset and first-owner framework therefore applies to fixed-gap prime pairs, including twin primes at \\(h=2\\).

### 14.2 Prime \\(k\\)-tuple residue patterns

For offsets

\\[ h_1,\ldots,h_k, \\]

consider the tuple

\\[ x+h_1,\ldots,x+h_k. \\]

At modulus \\(p\\), let \\(\nu_p\\) be the number of distinct residues in

\\[ \\{-h_1,\ldots,-h_k\\}\pmod p. \\]

Then the exact complete-wheel acceptable count is

\\[ \boxed{ \prod\_{p\mid W}(p-\nu_p). } \\]

This is universal CRT arithmetic for any finite offset pattern and squarefree wheel.

### 14.3 Additive convolution and Fourier analysis

Define the unit-residue indicator on \\(G_W\\):

\\[ u_W(x)= \mathbf1\_{\gcd(x,W)=1}. \\]

The paired acceptable count is its additive self-convolution:

\\[ \boxed{ |\mathcal A_W(E)| = \sum\_{a\in G_W} u_W(a)\\,u_W(E-a). } \\]

Using the discrete Fourier transform, the same quantity has the exact spectral expression

\\[ \boxed{ |\mathcal A_W(E)| = \frac1W \sum\_{k=0}^{W-1} \widehat u_W(k)^2 e^{2\pi i kE/W}, } \\]

where

\\[ \widehat u_W(k)= \sum\_{a=0}^{W-1} u_W(a)e^{-2\pi ika/W}. \\]

For a primorial, these Fourier coefficients are Ramanujan sums.

This is another universal mathematical representation of the complete finite Ordered Coset population. It permits study of additive correlations and phase distributions in frequency coordinates.

### 14.4 Exact Species placement

Each physical coordinate has a full prime-exponent factorization

\\[ X=\prod_pp^{e_p}. \\]

Its Exact Species histogram is

\\[ h_a(X)=\\#\\{p:e_p=a\\}. \\]

The Ordered Coset controls modular position, while the Exact Species determines the factorization class realized at that position.

Combining them gives source/placement coordinates of the form

\\[ \boxed{ \bigl(E,j,a,\lambda(L),\lambda(U), \operatorname{LPF}(L), \operatorname{LPF}(U)\bigr). } \\]

This provides a mathematical interface to the native paired species and cofactor-window modules.

### 14.5 Secant–Parabola witness geometry

For an even target \\(E=2M\\),

\\[ L=M-R,\qquad U=M+R. \\]

Their product is

\\[ \boxed{ C=LU=M^2-R^2. } \\]

The corresponding quadratic is

\\[ \boxed{ x^2-Ex+C=0. } \\]

Its discriminant is

\\[ \boxed{ E^2-4C=4R^2. } \\]

For legal odd endpoints \\(L,U\ge3\\),

\\[ \boxed{ \Omega(C)=2 \iff L,U\text{ are both prime}. } \\]

Ordered Coset OMC supplies the exact modular placement constraints for these Secant–Parabola products.

### 14.6 Signed stage transport

Let \\(S_M\\) and \\(S\_{M+1}\\) be properly matched source-preserving finite candidate populations at consecutive midpoints.

If \\(G_M\\) is the witness count, \\(L_M\\) the loss count, \\(A_M\\) the retained gain count, and \\(T_M\\) the new entrant count, the exact transport identity is

\\[ \boxed{ G\_{M+1}+L_M=G_M+A_M+T_M. } \\]

Ordered Cosets can label these transitions by their modular phases, quotient movements, and first-owner states.

This is the connection to ESR6 signed turnover and prime-anchor continuance.

## 15. What the research establishes to infinity, and what is bounded

The reviewed project records support the following status distinctions.

| Mathematical statement                                 | Status                                                | Domain                                         |
| ------------------------------------------------------ | ----------------------------------------------------- | ---------------------------------------------- |
| Full quotient/remainder reconstruction                 | Universal arithmetic; Lean-source verified            | Every integer and positive modulus             |
| Forward-distance/defect phase equivalence              | Universal arithmetic                                  | Every positive modulus                         |
| Complement borrow and exact quotient transport         | Universal arithmetic; Lean-source verified            | Every legal complementary pair                 |
| Affine coset description of a modular strike           | Universal arithmetic                                  | Every modulus dividing the declared frame      |
| Mirrored phase collision \\(p\mid2M\\)                 | Universal arithmetic; Lean-source verified            | All prime stages and midpoints                 |
| Pairwise-coprime CRT intersection cells                | Universal arithmetic; Lean-source verified            | Every finite generator family                  |
| Complete paired survivor product                       | Universal arithmetic; Lean-source verified            | Every finite squarefree frame                  |
| New-prime coset lifting                                | Universal arithmetic                                  | Every admissible prime extension               |
| Complete block and clipped remainder counts            | Universal arithmetic; Lean-source verified            | Every admissible finite interval               |
| Proper prime-self rescue and placed Prefix             | Lean-source verified                                  | Native stage and physical-window hypotheses    |
| Higher prime-power cosets and exact valuations         | Universal arithmetic                                  | Every compatible modulus and depth             |
| First-owner disjoint partition                         | Universal finite-set arithmetic; Lean-source verified | Every finite physical obstruction carrier      |
| Pair, triple, and higher raw CRT intersections         | Universal arithmetic                                  | Every finite generator subset                  |
| Fourth/fifth Bonferroni sandwich                       | Universal finite-set arithmetic; Lean-source verified | Every finite obstruction family                |
| Profinite, reflection, and coset-refinement topologies | Exact mathematical constructions                      | Compatible finite and infinite modulus systems |
| Universal strict positive witness budget               | Active theorem objective                              | All eligible even targets                      |

### 15.1 October 23 S03 bounded verification

The S03 review reports

Independent deterministic arithmetic assertions

# 266,436 / 266,436

Passed across the recorded Full Modular, complement-borrow, Ordered CRT, Wave, physical-placement, and OMC owner tests.

The stated verification domains include:

- Full quotient/remainder signatures for \\(0\le N\le400\\), \\(1\le d\le60\\).
- Reflected complement and borrow identities for even targets from 6 through 200 over the declared modulus set.
- CRT frames \\(6,30,210\\) for even targets from 6 through 240.
- New-prime lifts, three absolute Wave blocks, and physically clipped prime-self rescue.
- Strict prime-source OMC ledgers for \\(3\le M\le250\\) and the recorded owner thresholds.

The October 23 S05 physical Prefix campaign separately reports 11,015 / 11,015 passed checks across its declared CRT, next-prime, proper-survivor, and clipped-block domains.

### 15.2 Native Lean correspondence

The reviewed source identifies the following exact interfaces:

| Source module or family                               | Mathematical role                                             |
| ----------------------------------------------------- | ------------------------------------------------------------- |
| `ModularSignatureDirectArithmetic_v3`                 | Canonical \\((Q,r)\\), reconstruction, rebasing               |
| `ModularSignatureKernelOperations`                    | Arithmetic normalization and complement borrow                |
| `FullModularQuotientBands`                            | Quotient bands and reciprocal modular rails                   |
| `CRTFiniteProductCount`                               | Finite pairwise-coprime CRT products                          |
| `PrimeGeneratorCRT`                                   | Generator-specific paired residue counts                      |
| `CRTCanonicalBlock`                                   | Ordered natural representatives of CRT classes                |
| `CRTOffsetSemantics`                                  | MUR radius interpretation and conditional prime certification |
| `PrimorialBlockTransfer`                              | Repeated-block congruence invariance                          |
| `FlickerPhysicalBridge`                               | Absolute Wave-to-MUR transport                                |
| `TrackA_ExactPlacedPrefix_v0_2_1`                     | Corrected finite physical Prefix cardinalities                |
| `LPFAffineIntersectionCounts` and related K09 modules | Ordered affine pair/triple intersections and overlap ledgers  |
| `TrackF_ES_PhysicalSignaturePlacement`                | Exact species and endpoint placement fibers                   |

The S03 checkpoint also records explicit typed adapter targets connecting physically clipped CRT cells to ESR4 proper-support incidences and ESR5 source/radius stage certificates. These targets preserve the original source, radius, and owner hypotheses.

## 16. Consolidated mathematical structure

The complete relationship can be expressed as

\\[ \boxed{ \begin{gathered} \text{Full Modular Signature }C_d(X)=(Q,r)\\\\[4pt] \Downarrow\\\\[4pt] G_W=\mathbb Z/W\mathbb Z,\quad K_p=\ker(\pi_p)\\\\[4pt] \Downarrow\\\\[4pt] \mathcal B_p(M) =(M+K_p)\cup(-M+K_p)\\\\[4pt] \Downarrow\\\\[4pt] \mathcal C\_{J,\varepsilon}(M) =\bigcap\_{p\in J}(\varepsilon(p)M+K_p)\\\\[4pt] \Downarrow\\\\[4pt] |\mathcal A_W(E)| =\prod\_{p\mid W}(p-\nu_p(E))\\\\[4pt] \Downarrow\\\\[4pt] L=jW+a,\quad U=E-L\\\\[4pt] \Downarrow\\\\[4pt] \text{Physical clipping, parity, prime-self correction}\\\\[4pt] \Downarrow\\\\[4pt] \text{Exact Species and proper LPF first ownership}\\\\[4pt] \Downarrow\\\\[4pt] R=M-L,\quad LU=M^2-R^2\\\\[4pt] \Downarrow\\\\[4pt] \text{MUR physical witness and obstruction capacity}. \end{gathered} } \\]

The three central identities are:

Affine-coset obstruction:

\\[ \boxed{ R\equiv\pm M\pmod p. } \\]

Complete CRT survivor count:

\\[ \boxed{ |\mathcal A_W(E)| = \prod\_{p\mid W}(p-\nu_p(E)). } \\]

Physical first-owner conservation:

\\[ \boxed{ |\mathcal G_M|+\sum_p|F_p(M)| = |\mathcal R_M|. } \\]

The first identifies each prime's two mirrored obstruction positions. The second counts all complete-period modular survivors exactly. The third counts the actual physical witness population after proper first-owner assignment.

Ordered Coset OMC therefore provides an exact algebraic bridge between modular structure and physical obstruction accounting. It represents every divisor stage as an affine coset, every simultaneous modular strike as a CRT intersection, every absolute position through its quotient and residue, and every blocked physical candidate through its first active proper owner.

Its universally proven arithmetic supplies the classification, periodicity, intersection, and conservation identities. The continuing Goldbach closure work uses those identities to develop the additional target-uniform strict capacity and uninterrupted witness-survival comparisons.

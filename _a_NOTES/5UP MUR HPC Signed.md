# 5UP / MUR / FiberSpace — Signed Stage Recurrence and Twin-Flicker T5

## 1. The central mathematical advancement

Twin-Flicker T5 converts the arithmetic obstruction of a twin-prime candidate into an exact, stage-by-stage count of forbidden prime-cofactor residues.

The original Flicker research measured changes in prime-pair occupancy as factorial Waves advanced. T5 provides a more specialized arithmetic description: at sufficiently deep prime stages, a newly obstructed endpoint has a semiprime representation, and its prime cofactor can be tested through one explicitly determined forbidden residue at each earlier prime.

This yields two central identities.

The local signed discrepancy is

\\[ \boxed{ J\_\ell=C\_--(\ell-1)M\_\ell. } \\]

The cumulative signed recurrence is

\\[ \boxed{ \mathcal E\_{\mathrm{new}} = (\ell-2)\mathcal E\_{\mathrm{old}} + B\_{\mathrm{old}}J\_\ell. } \\]

Together, they transform repeated finite modular exclusions into an exact integer recurrence.

The conceptual progression is

Twin-prime candidate pair

\\(x,\ x+2\\)

Proper obstruction stage \\(q\\)

First-prime ownership and square/cube frontiers

Semiprime cofactor rail

\\(y=qp,\quad p\text{ prime},\ p\ge q\\)

Unique forbidden cofactor phase

\\(p\equiv\pm2q^{-1}\pmod\ell\\)

Exact signed recurrence

Local \\(J\_\ell\\), cumulative \\(\mathcal E\\), finite-window capacity

The main accomplishment is the reduction in arithmetic complexity: a two-endpoint problem becomes a one-dimensional prime-cofactor occupancy problem, and each earlier prime contributes one forbidden nonzero residue class.

### Mathematical and formal scope

The T5 checkpoint records three levels of established results:

| Level                                                           | Scope                                                                                          | Status                                    |
| --------------------------------------------------------------- | ---------------------------------------------------------------------------------------------- | ----------------------------------------- |
| Modular inverse and local cofactor capacity                     | Every eligible prime pair \\(5\le\ell\<q\\)                                                    | Universal arithmetic identities           |
| Local \\(J\_\ell\\) and cumulative \\(\mathcal E\\) recurrences | Every integer-valued stage satisfying their definitions                                        | Universal identities; compiled Lean audit |
| T1–T5 computational validation                                  | Exact 5-million baseline, randomized ranges through 10 billion, and 5,528 inverse-phase checks | Finite-exact                              |

The remaining theorem-development target is to obtain a uniform arithmetic bound on the actual finite-window one-residue occupancies \\(M\_\ell\\), and hence on the cumulative signed discrepancy.

## 2. How the research developed from T1 to T5

The project's October 6 Twin-Flicker T1→T5 Cofactor-Space & Lean Kernel Checkpoint records the progression.

| Stage | Mathematical improvement                                                      | Application                                            |
| ----- | ----------------------------------------------------------------------------- | ------------------------------------------------------ |
| T1    | Exact \\(+2\\) pair occupancy through factorial Waves                         | Baseline twin-prime Flicker                            |
| T2    | Two forbidden multiplier phases at each external prime                        | Exact CRT local capacity                               |
| T3    | Separate primorial support from smooth depth; introduce signed local gain     | Compare prime-stage discrepancies                      |
| T4    | Cube-cutoff reduction to prime-cofactor semiprime rails                       | Replace pair-space counting with cofactor counting     |
| T4R   | Randomized high-range structural stress                                       | Test rail identities and population-sensitive behavior |
| T5    | One forbidden nonzero cofactor residue per earlier prime; integral recurrence | Exact finite-window obstruction accounting             |

### 2.1 T1: the original paired Flicker population

Let

\\[ A=N! \\]

and consider the twin-prime pair

\\[ \boxed{ L_j(r)=jA+r,\qquad U_j(r)=jA+r+2. } \\]

Each pair belongs to one of the four exact classifications:

| Class | Lower endpoint | Upper endpoint |
| ----- | -------------- | -------------- |
| PP    | Prime          | Prime          |
| PC    | Prime          | Composite      |
| CP    | Composite      | Prime          |
| CC    | Composite      | Composite      |

The initial 5-million baseline recorded 348,513 primes and 32,463 global odd \\(+2\\) prime-pair starts. The independent generation audit covered 4,999,999 rows with zero mismatches.

This established the finite computational reference against which later modular and cofactor reductions were checked.

### 2.2 T2: two forbidden phases

Let \\(q>N\\) be prime. The two endpoints are divisible by \\(q\\) at multiplier phases

\\[ \boxed{ j_L\equiv-rA^{-1}\pmod q } \\]

and

\\[ \boxed{ j_U\equiv-(r+2)A^{-1}\pmod q. } \\]

Their difference corresponds to the gap 2. Since \\(q\\) is an odd external prime, the phases are distinct.

Therefore the number of allowed multiplier residues is

\\[ \boxed{q-2.} \\]

The exact local survival fraction is

\\[ \boxed{\frac{q-2}{q}.} \\]

T2 also incorporated the distinction between raw divisibility and proper composite obstruction, including the prime endpoint's terminal self-zero.

### 2.3 T3: introducing the signed stage gain

T3 generalized factorial anchors to

\\[ \boxed{ B=\Gamma P^\\#, } \\]

with \\(\Gamma\\) supported on the primes already included in \\(P^\\#\\).

For a prime stage \\(q\\), let:

- \\(S_q\\) be the number of candidates entering the stage.
- \\(R_q\\) be the number of candidates removed at the stage.

The signed local gain was defined as

\\[ \boxed{ G_q=2S_q-qR_q. } \\]

The complete-period reference removes the fraction \\(2/q\\) of candidates.

Hence \\(G_q\\) measures the exact integer difference between the actual removal and that reference.

The normalized diagnostic was

\\[ \boxed{ Z_q=\frac{G_q}{\sqrt{qS_q}}. } \\]

The denominator is useful for describing experimental scale. The numerator \\(G_q\\) is the arithmetic quantity retained for exact proof work.

### 2.4 T4: the decisive cube-cutoff reduction

T4 discovered that, after a specific square/cube frontier, an endpoint newly struck at prime stage \\(q\\) has an especially simple factorization.

This is where T5's cofactor representation originates.

## 3. The cube-cutoff semiprime theorem

Let \\(X\\) be the maximum physical endpoint in a finite search window.

Suppose \\(q\\) is a prime stage satisfying

\\[ \boxed{q^3>X.} \\]

Consider a composite endpoint \\(y\le X\\) whose least prime factor is \\(q\\).

Every prime factor of \\(y\\) is at least \\(q\\).

If \\(y\\) had three or more prime factors counted with multiplicity, then

\\[ y\ge q^3>X. \\]

Therefore \\(y\\) has exactly two prime factors counted with multiplicity.

Hence

\\[ \boxed{ y=qp, \qquad p\text{ prime}, \qquad p\ge q. } \\]

This is a universal arithmetic theorem, valid for every finite bound \\(X\\) and every prime stage satisfying the stated hypotheses.

The equality \\(p=q\\) includes the square \\(q^2\\).

### 3.1 Why the theorem is computationally important

Before the cube cutoff, a newly struck endpoint can have several factor-depth classes.

After the cutoff, the entire proper first-owner population at stage \\(q\\) is contained in the ordered semiprime family

\\[ \boxed{ \\{qp:p\ge q,\ p\text{ prime},\ qp\le X\\}. } \\]

Instead of representing a general composite endpoint, the engine needs only the prime cofactor \\(p\\).

This gives a one-dimensional factor rail.

For \\(X=5,000,000\\),

\\[ 173^3=5,177,717>5,000,000. \\]

Thus every stage \\(q\ge173\\) enters the semiprime regime.

### 3.2 The fixed-largest-factor and first-owner connection

For

\\[ y=qp,\qquad q\le p, \\]

we have

\\[ \boxed{ \operatorname{LPF}(y)=q, \qquad \operatorname{GPF}(y)=p. } \\]

The two factors supply distinct arithmetic coordinates.

The stage prime \\(q\\) is the first-owner coordinate. The prime cofactor \\(p\\) determines the location along the semiprime rail.

This provides a direct connection to the project's Exact Species, LPF/GPF, ordered prime-cofactor, and Track C source-fiber structures.

## 4. The modulo-3 orientation theorem

T4 also identifies the unique \\(+2\\) orientation of each semiprime rail.

Let

\\[ y=qp \\]

with \\(q,p>3\\) prime.

Both primes are congruent to \\(1\\) or \\(2\\) modulo 3, so

\\[ y\bmod3\in\\{1,2\\}. \\]

There are two natural adjacent-pair placements:

\\[ (y-2,y) \\]

and

\\[ (y,y+2). \\]

If

\\[ y\equiv1\pmod3, \\]

then

\\[ y+2\equiv0\pmod3. \\]

The mod-3-admissible orientation is

\\[ \boxed{(y-2,y).} \\]

If

\\[ y\equiv2\pmod3, \\]

then

\\[ y-2\equiv0\pmod3. \\]

The admissible orientation is

\\[ \boxed{(y,y+2).} \\]

Therefore each semiprime \\(qp\\), with both factors greater than 3, determines exactly one orientation surviving the mod-3 filter.

This is a universal modular theorem.

The stage removal problem becomes counting those prime cofactors \\(p\\) whose uniquely oriented opposite endpoint survives the earlier prime filters.

That is precisely the starting point of T5.

## 5. T5: the unique forbidden nonzero cofactor residue

Fix a semiprime rail

\\[ \boxed{y=qp} \\]

where \\(q,p>3\\) are prime and \\(p\ge q\\).

Let \\(\ell\\) be an earlier prime satisfying

\\[ \boxed{5\le\ell\<q.} \\]

Because \\(p\ge q>\ell\\), both \\(q\\) and \\(p\\) are nonzero modulo \\(\ell\\).

Consequently, \\(q^{-1}\\) exists modulo \\(\ell\\).

### 5.1 Left-oriented rail: \\(y=qp\\) is the upper endpoint

The pair is

\\[ \boxed{(qp-2,qp).} \\]

The opposite endpoint is divisible by \\(\ell\\) when

\\[ \ell\mid qp-2. \\]

Equivalently,

\\[ qp\equiv2\pmod\ell. \\]

Multiplying by \\(q^{-1}\\),

\\[ \boxed{ p\equiv2q^{-1}\pmod\ell. } \\]

This is the unique forbidden cofactor residue for the \\(qp-2\\) orientation.

### 5.2 Right-oriented rail: \\(y=qp\\) is the lower endpoint

The pair is

\\[ \boxed{(qp,qp+2).} \\]

The opposite endpoint is divisible by \\(\ell\\) when

\\[ qp+2\equiv0\pmod\ell. \\]

Thus

\\[ \boxed{ p\equiv-2q^{-1}\pmod\ell. } \\]

This is the unique forbidden cofactor residue for the \\(qp+2\\) orientation.

### 5.3 Exact local cofactor capacity

Because \\(p\\) is prime and \\(p>\ell\\), its residue belongs to

\\[ (\mathbb Z/\ell\mathbb Z)^\times. \\]

There are exactly

\\[ \ell-1 \\]

nonzero residue classes.

The opposite endpoint excludes one of them.

Therefore the local cofactor capacity is

\\[ \boxed{ \ell-2\text{ admissible classes among }\ell-1. } \\]

Equivalently, the exact complete-period retention fraction is

\\[ \boxed{ \alpha\_\ell=\frac{\ell-2}{\ell-1}. } \\]

This is the key T5 theorem.

Its scope is every eligible pair of primes \\(5\le\ell\<q\\), both admissible rail orientations, and every prime cofactor \\(p\ge q\\).

### 5.4 Why T5 uses \\((\ell-1)\\) instead of \\(\ell\\)

The earlier raw twin-prime sieve considers arbitrary integer residues modulo \\(\ell\\).

Its local fraction is

\\[ \frac{\ell-2}{\ell}. \\]

T5 works specifically with prime cofactors \\(p>\ell\\). Their admissible modular domain already consists of nonzero residues, giving \\(\ell-1\\) available classes.

Only one additional nonzero class is excluded by the opposite endpoint.

Hence:

| Arithmetic space       | Initial local classes | Forbidden classes | Retained fraction       |
| ---------------------- | --------------------- | ----------------- | ----------------------- |
| Raw twin-pair integers | \\(\ell\\)            | 2                 | \\((\ell-2)/\ell\\)     |
| T5 prime cofactors     | \\(\ell-1\\)          | 1 additional      | \\((\ell-2)/(\ell-1)\\) |

This difference is the essential normalization change between T2/T3 and T5.

The cofactor representation uses an already established prime property to reduce the local counting problem by one forbidden residue.

## 6. T5's local signed discrepancy

Let \\(\mathcal C\_-\\) be the finite prime-cofactor population entering stage \\(\ell\\).

Define

\\[ \boxed{ C\_-=|\mathcal C\_-|. } \\]

Let

\\[ \boxed{ M\_\ell = \\#\\{p\in\mathcal C\_-: p\equiv r\_\ell\pmod\ell\\}, } \\]

where the forbidden residue is

\\[ r\_\ell= \begin{cases} 2q^{-1}\bmod\ell,&qp-2\text{ orientation},\\\ -2q^{-1}\bmod\ell,&qp+2\text{ orientation}. \end{cases} \\]

After removing that residue class, the surviving population is

\\[ \boxed{ C\_+=C\_--M\_\ell. } \\]

The complete-period local retention fraction is

\\[ \alpha\_\ell=\frac{\ell-2}{\ell-1}. \\]

Thus the complete-period reference population is

\\[ C\_-^{\rm ref} = \frac{\ell-2}{\ell-1}C\_-. \\]

Define the signed local discrepancy by clearing the denominator:

\\[ \boxed{ J\_\ell = (\ell-1)C\_+-(\ell-2)C\_-. } \\]

Substituting \\(C\_+=C\_--M\_\ell\\),

\\[ J\_\ell = (\ell-1)(C\_--M\_\ell)-(\ell-2)C\_-. \\]

Collecting terms gives

\\[ \boxed{ J\_\ell=C\_--(\ell-1)M\_\ell. } \\]

This is T5's exact local identity.

### 6.1 Interpretation of the sign

The actual surviving population satisfies

\\[ \boxed{ C\_+ = \frac{\ell-2}{\ell-1}C\_- + \frac{J\_\ell}{\ell-1}. } \\]

Therefore:

- \\(J\_\ell>0\\): the stage retains more candidates than its complete-period reference.
- \\(J\_\ell=0\\): the stage agrees exactly with that reference.
- \\(J\_\ell<0\\): the stage retains fewer candidates than the reference.

These are arithmetic classifications of a finite, explicitly counted population.

A positive \\(J\_\ell\\) is a local retention credit; a negative \\(J\_\ell\\) is a local occupancy deficit.

### 6.2 Universal local bounds

The removal count always satisfies

\\[ 0\le M\_\ell\le C\_-. \\]

Therefore

\\[ \boxed{ -(\ell-2)C\_-\le J\_\ell\le C\_-. } \\]

The positive and negative parts can be defined as

\\[ J\_\ell^+=\max(J\_\ell,0), \\]

\\[ J\_\ell^-=\max(-J\_\ell,0). \\]

Then

\\[ \boxed{ J\_\ell=J\_\ell^+-J\_\ell^-. } \\]

These bounds and identities are valid for every finite cofactor population, including arbitrarily large prime stages.

The research seeks sharper bounds by exploiting the arithmetic structure of the prime-cofactor set, its physical interval, and the previously imposed residue exclusions.

## 7. A complete numerical example: stage \\(q=11\\)

Consider the semiprime stage

\\[ \boxed{q=11.} \\]

Select the prime cofactors

\\[ \boxed{ \mathcal C_0= \\{11,17,23,29,41,47,53\\}. } \\]

Each of these primes satisfies

\\[ p\equiv2\pmod3. \\]

Since

\\[ 11\equiv2\pmod3, \\]

their products satisfy

\\[ 11p\equiv1\pmod3. \\]

Thus the admissible orientation is

\\[ \boxed{(11p-2,11p).} \\]

This is a selected finite cofactor cohort for illustrating the recurrence.

### 7.1 Applying the earlier prime \\(\ell=5\\)

Since

\\[ 11\equiv1\pmod5, \\]

we have

\\[ 11^{-1}\equiv1\pmod5. \\]

Therefore the forbidden cofactor residue is

\\[ \boxed{ p\equiv2\pmod5. } \\]

Among the seven selected prime cofactors, the forbidden values are

\\[ 17,\quad47. \\]

Indeed,

\\[ 11(17)-2=185=5\cdot37, \\]

\\[ 11(47)-2=515=5\cdot103. \\]

Thus

\\[ C\_-=7,\qquad M_5=2,\qquad C\_+=5. \\]

The exact local signed discrepancy is

\\[ J_5=7-(5-1)(2). \\]

Hence

\\[ \boxed{J_5=-1.} \\]

The complete-period reference is

\\[ 7\cdot\frac34=\frac{21}{4}. \\]

The actual count is 5, giving

\\[ 5-\frac{21}{4}=-\frac14. \\]

Multiplying by 4 recovers \\(J_5=-1\\).

### 7.2 Applying the earlier prime \\(\ell=7\\)

The remaining cofactor population is

\\[ \boxed{\mathcal C_1=\\{11,23,29,41,53\\}.} \\]

Modulo 7,

\\[ 11\equiv4,\qquad 4^{-1}\equiv2. \\]

Therefore

\\[ \boxed{ p\equiv2\cdot2\equiv4\pmod7. } \\]

The forbidden values are

\\[ 11,\quad53. \\]

Their opposite endpoints are

\\[ 11(11)-2=119=7\cdot17, \\]

\\[ 11(53)-2=581=7\cdot83. \\]

Thus

\\[ C\_-=5,\qquad M_7=2,\qquad C\_+=3. \\]

The local discrepancy is

\\[ J_7=5-(7-1)(2). \\]

Therefore

\\[ \boxed{J_7=-7.} \\]

The final selected cofactor population is

\\[ \boxed{ \mathcal C_2=\\{23,29,41\\}. } \\]

Their corresponding opposite endpoints are

\\[ 11(23)-2=251, \\]

\\[ 11(29)-2=317, \\]

\\[ 11(41)-2=449. \\]

All three are prime, giving the actual twin-prime pairs

\\[ (251,253),\qquad (317,319),\qquad (449,451). \\]

### 7.3 Exact stage ledger

| Stage                   | Incoming \\(C\_-\\) | Removed \\(M\_\ell\\) | Surviving \\(C\_+\\) | \\(J\_\ell\\) |
| ----------------------- | ------------------- | --------------------- | -------------------- | ------------- |
| Initial selected cohort | 7                   | —                     | 7                    | —             |
| \\(\ell=5\\)            | 7                   | 2                     | 5                    | −1            |
| \\(\ell=7\\)            | 5                   | 2                     | 3                    | −7            |

This example demonstrates how unique forbidden cofactor residues generate a complete stagewise survivor calculation through elementary modular inversion and exact finite cardinalities.

## 8. The cumulative T5 discrepancy

The local \\(J\_\ell\\) describes one prime-stage transition. T5's main development is the exact recurrence combining all such transitions.

Let the earlier cofactor-mask primes be

\\[ 5\le\ell_1<\ell_2<\cdots<\ell_k\<q. \\]

Define the cumulative retained-class product

\\[ \boxed{ A_k=\prod\_{i=1}^k(\ell_i-2) } \\]

and the cumulative nonzero-class product

\\[ \boxed{ B_k=\prod\_{i=1}^k(\ell_i-1). } \\]

Let \\(C_0\\) be the initial finite cofactor population, and let \\(C_k\\) be the surviving population after all \\(k\\) stages.

The complete-period retention fraction is

\\[ \boxed{ D_k=\frac{A_k}{B_k} = \prod\_{i=1}^k \frac{\ell_i-2}{\ell_i-1}. } \\]

T5 defines the cumulative integer discrepancy

\\[ \boxed{ \mathcal E_k=B_kC_k-A_kC_0. } \\]

Consequently,

\\[ \boxed{ C_k=C_0D_k+\frac{\mathcal E_k}{B_k}. } \\]

This is the exact separation between the complete-period cofactor reference and the observed finite cofactor population.

### 8.1 Derivation of the recurrence

Suppose the next stage is \\(\ell\\).

Then

\\[ A\_{\rm new}=(\ell-2)A\_{\rm old}, \\]

\\[ B\_{\rm new}=(\ell-1)B\_{\rm old}. \\]

By definition,

\\[ \mathcal E\_{\rm new} = B\_{\rm new}C\_+ - A\_{\rm new}C_0. \\]

Substituting,

\\[ \mathcal E\_{\rm new} = (\ell-1)B\_{\rm old}C\_+ - (\ell-2)A\_{\rm old}C_0. \\]

Add and subtract \\((\ell-2)B\_{\rm old}C\_-\\), then rearrange:

\\[ \mathcal E\_{\rm new} = (\ell-2) (B\_{\rm old}C\_--A\_{\rm old}C_0) + B\_{\rm old} ((\ell-1)C\_+-(\ell-2)C\_-). \\]

Using the definitions of \\(\mathcal E\_{\rm old}\\) and \\(J\_\ell\\),

\\[ \boxed{ \mathcal E\_{\rm new} = (\ell-2)\mathcal E\_{\rm old} + B\_{\rm old}J\_\ell. } \\]

This is a universal integer identity. It holds for every finite sequence of eligible stages and every integer-valued population sequence satisfying the stated definitions.

The project also compiled this identity as a Lean theorem in `TwinFlickerT5KernelAudit.lean`.

### 8.2 Completing the numerical example

For our selected \\(q=11\\) cohort:

\\[ C_0=7. \\]

At stage 5,

\\[ A_1=5-2=3,\qquad B_1=5-1=4. \\]

With \\(C_1=5\\),

\\[ \mathcal E_1=4(5)-3(7). \\]

Therefore

\\[ \boxed{\mathcal E_1=-1.} \\]

At stage 7,

\\[ A_2=3(7-2)=15, \\]

\\[ B_2=4(7-1)=24. \\]

With \\(C_2=3\\),

\\[ \mathcal E_2=24(3)-15(7). \\]

Therefore

\\[ \boxed{\mathcal E_2=-33.} \\]

Now verify the stage recurrence:

\\[ \mathcal E_2 = (7-2)\mathcal E_1+B_1J_7. \\]

Hence

\\[ \mathcal E_2=5(-1)+4(-7)=-33. \\]

The recurrence agrees exactly.

Cumulative T5 state — seven-cofactor example

| Stage   | \\(C_k\\) | \\(A_k\\) | \\(B_k\\) | \\(\mathcal E_k\\) |
| ------- | --------- | --------- | --------- | ------------------ |
| Initial | 7         | 1         | 1         | 0                  |
| After 5 | 5         | 3         | 4         | −1                 |
| After 7 | 3         | 15        | 24        | −33                |

Complete-period reference: \\(C_0D_2=7(15/24)=35/8\\). Actual survivors: 3. Signed difference: \\(3-35/8=-11/8=-33/24\\).

This example illustrates the exact arithmetic meaning of a negative cumulative discrepancy: the selected cofactor cohort has fewer survivors than the proportional complete-period reference, with the difference recorded precisely by \\(\mathcal E_2\\).

## 9. The general closed-form telescope

The recurrence also has a closed-form expression.

Let

\\[ a_i=\ell_i-2,\qquad b_i=\ell_i-1. \\]

Starting with \\(\mathcal E_0=0\\),

\\[ \mathcal E_i=a_i\mathcal E\_{i-1}+B\_{i-1}J_i. \\]

Expanding successively gives

\\[ \mathcal E_1=J_1, \\]

\\[ \mathcal E_2=a_2J_1+b_1J_2, \\]

and

\\[ \mathcal E_3 =a_3a_2J_1+a_3b_1J_2+b_2b_1J_3. \\]

In general,

\\[ \boxed{ \mathcal E_k = \sum\_{i=1}^k B\_{i-1}J_i \prod\_{r=i+1}^{k}(\ell_r-2). } \\]

The empty product is one.

This is an exact identity for every finite number of stages.

### 9.1 Normalized survivor decomposition

Divide by \\(B_k\\). Then

\\[ \boxed{ C_k = C_0\prod\_{i=1}^k\alpha_i + \sum\_{i=1}^k \frac{J_i}{\ell_i-1} \prod\_{r=i+1}^k\alpha_r, } \\]

where

\\[ \alpha_i=\frac{\ell_i-2}{\ell_i-1}. \\]

This gives a valuable interpretation.

An early-stage discrepancy contributes to the final survivor count after being multiplied by the retention fractions of all later stages.

A late-stage discrepancy has fewer remaining retention factors.

The recurrence therefore naturally expresses the propagation of signed occupancy credits and deficits through successive prime stages.

### 9.2 A deterministic lower-bound theorem

Suppose we can establish arithmetic bounds

\\[ \boxed{ J_i\ge-b_i^\* } \\]

for nonnegative integers \\(b_i^\*\\).

Then

\\[ \boxed{ \mathcal E_k \ge -\sum\_{i=1}^k B\_{i-1}b_i^\* \prod\_{r=i+1}^k(\ell_r-2). } \\]

Consequently, the sufficient inequality

\\[ \boxed{ A_kC_0 > \sum\_{i=1}^k B\_{i-1}b_i^\* \prod\_{r=i+1}^k(\ell_r-2) } \\]

guarantees

\\[ \boxed{C_k>0.} \\]

This is an exact universal implication.

It identifies the remaining research problem precisely: obtain useful upper bounds for the negative local occupancy corrections, or equivalently useful lower bounds for the signed \\(J_i\\).

This is one of T5's strongest connections to deterministic survivor-capacity proofs.

## 10. The exact CRT capacity of cofactor space

The T5 local rule can also be combined across several earlier primes using CRT.

Let

\\[ Q=\\{\ell_1,\ldots,\ell_k\\} \\]

be the relevant earlier primes and define

\\[ \boxed{ L=\prod\_{\ell\in Q}\ell. } \\]

The complete reduced residue system modulo \\(L\\) has cardinality

\\[ \boxed{ \varphi(L)=\prod\_{\ell\in Q}(\ell-1)=B_k. } \\]

At every prime \\(\ell\\), one nonzero residue is forbidden.

Thus the complete cofactor-mask admissible population is

\\[ \boxed{ A_k=\prod\_{\ell\in Q}(\ell-2). } \\]

The exact fraction of reduced residue classes retained is

\\[ \boxed{ D_k=\frac{A_k}{B_k}. } \\]

This is a universal CRT theorem.

### 10.1 Why the finite prime-cofactor population is the important object

The reduced residue system gives the complete-period arithmetic capacity.

The physical cofactor rail consists of primes \\(p\\) in a bounded interval, often with additional orientation and earlier-stage restrictions.

Its actual residue occupancy is measured by

\\[ M\_\ell= \\#\\{p\in\mathcal C\_-:p\equiv r\_\ell\pmod\ell\\}. \\]

Thus the difficult quantity is an exact prime-cofactor count in one specified residue class.

This explains the narrowing achieved by T5:

\\[ \boxed{ \text{Twin-pair obstruction counting} \longrightarrow \text{prime cofactors in one arithmetic progression}. } \\]

The latter is a much more specific arithmetic target for exact PrefixMask queries, prime-distribution estimates, and first-owner capacity inequalities.

## 11. A further exact result: zero-mean phase balance

The T5 normalization has another useful arithmetic consequence.

This is a derived result from the same definitions, rather than a separately identified installed T5 theorem.

For one earlier prime \\(\ell\\), consider every nonzero residue \\(r\\) modulo \\(\ell\\).

Let

\\[ M_r=\\#\\{p\in\mathcal C\_-:p\equiv r\pmod\ell\\}. \\]

Every prime cofactor in the eligible population belongs to exactly one nonzero residue class.

Therefore

\\[ \boxed{ \sum\_{r=1}^{\ell-1}M_r=C\_-. } \\]

For each phase, define

\\[ J_r=C\_--(\ell-1)M_r. \\]

Summing over the nonzero residues,

\\[ \begin{aligned} \sum\_{r=1}^{\ell-1}J_r &=(\ell-1)C\_- -(\ell-1)\sum\_{r=1}^{\ell-1}M_r\\\ &=0. \end{aligned} \\]

Hence

\\[ \boxed{ \sum\_{r=1}^{\ell-1}J_r=0. } \\]

Universal arithmetic theorem: Across the complete set of nonzero cofactor phases, the local signed discrepancy has exact zero sum.

This is an important balancing identity.

The individual T5 phase selected by \\(q^{-1}\\) may have positive or negative discrepancy, while the full residue-phase family is centered exactly at zero.

### 11.1 Phase-energy identity

Set \\(m=\ell-1\\). Since

\\[ J_r=m\left(\frac{C\_-}{m}-M_r\right), \\]

we have

\\[ \boxed{ \sum\_{r=1}^{m}J_r^2 = m^2 \sum\_{r=1}^{m} \left(M_r-\frac{C\_-}{m}\right)^2. } \\]

This gives an exact relationship between signed discrepancy energy and the nonuniformity of the finite prime-cofactor residue counts.

One immediate bound is

\\[ \boxed{ |J_r|\le \sqrt{\sum\_{a=1}^{m}J_a^2}. } \\]

The research opportunity is to obtain structurally useful bounds for the phase-energy term using cofactor spacing, residue geometry, and the current finite-prefix indexing infrastructure.

This would create an additional route to bounding local T5 corrections.

## 12. Returning T5 to the original Twin-Flicker gain

The original pair-space signed gain was

\\[ \boxed{ G_q=2S_q-qR_q, } \\]

where \\(S_q\\) is the incoming rough-pair population and \\(R_q\\) is the actual proper stage-\\(q\\) removal count.

T4 identifies those late removals with eligible prime-cofactor rails.

Let \\(C_q\\) denote the initial eligible cofactor-rail population for stage \\(q\\).

Define the complete-period cofactor retention product

\\[ \boxed{ D(q)= \prod\_{\substack{5\le\ell\<q\\\\\ell\text{ prime}}} \frac{\ell-2}{\ell-1}. } \\]

The finite cofactor survival discrepancy is

\\[ \boxed{ \delta_q=R_q-C_qD(q). } \\]

Now substitute

\\[ R_q=C_qD(q)+\delta_q \\]

into the original pair-space gain.

We obtain

\\[ G_q=2S_q-qC_qD(q)-q\delta_q. \\]

Equivalently,

\\[ \boxed{ G_q= \underbrace{(2S_q-qC_qD(q))}\_{\text{reference structural term}} - \underbrace{q(R_q-C_qD(q))}\_{\text{cofactor discrepancy contribution}}. } \\]

This identity was included in the direct Lean T5 audit over \\(\mathbb Q\\).

Because T5 gives

\\[ R_q-C_qD(q)=\frac{\mathcal E_k}{B_k}, \\]

the pair-space gain can also be written

\\[ \boxed{ G_q= 2S_q-qC_qD(q) - q\frac{\mathcal E_k}{B_k}. } \\]

This is the mathematical bridge from the original Flicker measurements to the signed T5 recurrence.

The large pair-space discrepancy can be analyzed through a finite prime-cofactor discrepancy multiplied by the stage prime \\(q\\).

### 12.1 The \\(q=509\\) example

The T4 checkpoint records a particularly informative case.

For the physical cutoff \\(X=5,000,000\\), anchor \\(B=5,040\\), and prime stage \\(q=509\\), the exact counts were

\\[ S_q=50,738, \\]

\\[ R_q=285. \\]

Therefore

\\[ G_q=2(50,738)-509(285). \\]

Hence

\\[ \boxed{G_q=-43,589.} \\]

The candidate prime-cofactor population was

\\[ C_q=1,115. \\]

The 285 surviving rails separated into:

\\[ 217 \\]

with prime opposite endpoints, and

\\[ 68 \\]

with rough-semiprime opposite endpoints.

The finite audit attributed only \\(+2\\) to the ordinary interval-boundary contribution, with the full-block contribution equal to \\(-43,591\\).

This result motivated the cofactor-space reduction: the large signed stage gain is associated with the distribution of allowable semiprime rails across modular phases.

T5 isolates that distribution into the \\(M\_\ell\\) counts.

## 13. The statistical diagnostics \\(Z_q\\) and \\(H_q\\)

The research used two normalized diagnostics to study how the exact signed quantities behaved over large computational windows.

### 13.1 T3's original \\(Z_q\\)

The original normalization was

\\[ \boxed{ Z_q=\frac{2S_q-qR_q}{\sqrt{qS_q}}. } \\]

At the 5-million baseline, the largest observed absolute value was approximately

\\[ |Z|\_{\max}=9.835699. \\]

The randomized high-range runs subsequently measured:

| Finite experimental range         | Reported stages | Largest observed \\(\lvert Z\rvert\\) |
| --------------------------------- | --------------- | ------------------------------------- |
| Through 5 million                 | Baseline        | 9.835699                              |
| Random windows through 1 billion  | 103,176         | 12.612021                             |
| Random windows through 10 billion | 212,535         | 17.869711                             |

The later large excursions arose in sparse late-stage rail populations.

This motivated a population-sensitive diagnostic based directly on the cofactor population.

### 13.2 T5's \\(H_q\\)

T5 introduced

\\[ \boxed{ H_q= \frac{R_q-C_qD(q)} {\sqrt{C_qD(q)(1-D(q))}}. } \\]

This scales the observed cofactor discrepancy by the size of the candidate population and its complete-period retention fraction.

In the finite 1-billion and 10-billion experiments, the well-populated regime \\(C_q\ge50\\) exhibited a more stable normalized behavior under \\(H_q\\) than under the earlier \\(Z_q\\).

The theorem-facing quantity remains the exact integer

\\[ \boxed{\mathcal E_k=B_kC_k-A_kC_0.} \\]

The \\(H_q\\) and \\(Z_q\\) quantities are experimental diagnostics for identifying the scale and structure of arithmetic variation.

The future deterministic analysis can use those measurements to motivate suitable population-dependent bounds while proving the actual inequalities through integer arithmetic.

## 14. The exact finite validation record

The T1–T5 checkpoint contains several independent validation layers.

# 315,711

Randomized high-range prime-stage tests in T4R

# 80

Random physical windows through 10 billion

# 5,528

T5 inverse-phase rows checked through Lean API

# 0

Recorded T5 inverse-phase mismatches

Additional T5 validation

The T5 randomized event audit selected 35 exact cofactor events from the earlier billion-scale experimental populations. Every selected event passed the cofactor candidate, forbidden residue, stage removal, local \\(J\\), cumulative \\(\mathcal E\\), and direct discrepancy checks.

The complete 5,528-row cofactor-mask ledger was independently reconstructed using the accepted Lean-backed Bézout API, yielding zero mismatches.

These finite validations cover the exact structures used in the T5 model.

## 15. The Lean kernel status

The October 6 checkpoint documents successful compilation of

`TwinFlickerT5KernelAudit.lean`

against the organized `FiberSpace-Oct6_Combined` kernel.

The audit reused existing Track C and HPC modules, including the cofactor residue bridge, ordered prime-cofactor owner theory, prime-cofactor cosets, paired Prefix counts, periodic masks, PrefixMask index, and execution laws.

### 15.1 Accepted underlying theorem interfaces

The source audit identified formal results including:

| Lean theorem                                  | Arithmetic role                                              |
| --------------------------------------------- | ------------------------------------------------------------ |
| `prime_cofactor_cast_ne_zero`                 | Earlier-prime invertibility of later prime cofactors         |
| `source_zero_iff_cofactor_phase_of_inverse`   | Modular zero condition through inverse phase                 |
| `source_dvd_iff_cofactor_inverse_phase`       | Divisibility/cofactor-phase equivalence                      |
| `source_clear_iff_unshielded_cofactor_phases` | Earlier-prime clearance translated into cofactor conditions  |
| `mem_gpf_fiber_iff_ordered_prime_cofactor`    | Ordered prime-cofactor classification under the cubic cutoff |
| `gpf_fiber_eq_ordered_prime_cofactor_sources` | Exact source-set equivalence                                 |
| `mem_window_coset_iff_prime_cofactor`         | Prime-cofactor membership within the physical coset          |
| `window_coset_prime_cofactor_physical_bounds` | Exact physical product bounds                                |

These are the connections through which the cofactor arithmetic can be brought into the larger Track C source-budget theory.

### 15.2 Direct T5 theorems

The standalone compiled T5 audit proved:

`t5_local_J_identity_int`

\\[ \boxed{ J\_\ell=C\_--(\ell-1)M\_\ell } \\]

and

`t5_cumulative_E_recurrence_int`

\\[ \boxed{ \mathcal E\_{\rm new} = (\ell-2)\mathcal E\_{\rm old} + B\_{\rm old}J\_\ell. } \\]

It also included

`t5_flicker_decomposition`

for the pair-space/cofactor-space rational identity.

The reported foundational axioms were:

| Theorem                      | Reported Lean foundations         |
| ---------------------------- | --------------------------------- |
| Local \\(J\_\ell\\) identity | `propext`, `Quot.sound`           |
| Cumulative recurrence        | `propext`, `Quot.sound`           |
| Flicker decomposition        | `propext`, `choice`, `Quot.sound` |

These are standard Lean/Mathlib foundations.

The compiled audit establishes the integer identities. The proposed `TwinFlickerCofactorMask.lean` module is the next formal packaging step for the complete finite cofactor-set predicates, local occupancy, physical rail bijection, and cumulative count.

## 16. The next Lean implementation: a complete T5 arithmetic carrier

The project checkpoint proposes a reusable module with the following mathematical stages.

| Stage | Proposed theorem content                                                          |
| ----- | --------------------------------------------------------------------------------- |
| A     | Unique mod-3 orientation for the semiprime rail                                   |
| B     | Invertibility of the stage prime modulo every earlier prime                       |
| C     | Unique forbidden residue \\(p\equiv\pm2q^{-1}\pmod\ell\\)                         |
| D     | Exact \\((\ell-2)/(\ell-1)\\) local capacity                                      |
| E     | Exact finite prime-cofactor interval and physical bounds                          |
| F     | Count \\(M\_\ell\\) from the forbidden cofactor class                             |
| G     | Derive \\(J\_\ell=C\_--(\ell-1)M\_\ell\\)                                         |
| H     | Telescope to \\(\mathcal E_k=B_kC_k-A_kC_0\\)                                     |
| I     | Establish the bijection between surviving rails and proper stage-\\(q\\) removals |

The important integration principle is to reuse the accepted ordered prime-cofactor, cofactor-phase, and PrefixMask machinery.

This creates a direct chain from Lean-certified modular inverse arithmetic to physically meaningful twin-pair obstruction counts.

## 17. Associated modular rules and further extensions

Several additional arithmetic relationships fit naturally into T5.

### 17.1 CRT alignment of forbidden cofactor phases

For each earlier prime \\(\ell\\), the forbidden cofactor class is

\\[ p\equiv r\_\ell\pmod\ell. \\]

For a selected collection of distinct earlier primes, CRT combines a chosen family of residue conditions into a single class modulo

\\[ L=\prod\_\ell\ell. \\]

The admissible reduced-residue count is

\\[ \prod\_\ell(\ell-2). \\]

This provides a universal periodic structure for the corresponding integer cofactor candidates.

### 17.2 Generalization to several forbidden nonzero classes

Suppose a prime stage \\(\ell\\) has \\(f\\) forbidden nonzero residue classes among its \\(\ell-1\\) unit classes.

Then the local retained-class fraction is

\\[ \boxed{ \frac{\ell-1-f}{\ell-1}. } \\]

If \\(M\\) is the number removed from a finite candidate population \\(C\_-\\), define

\\[ \boxed{ J=fC\_--(\ell-1)M. } \\]

The cumulative discrepancy recurrence becomes

\\[ \boxed{ \mathcal E\_{\rm new} = (\ell-1-f)\mathcal E\_{\rm old} + B\_{\rm old}J. } \\]

This is a universal integer generalization of T5.

The T5 prime-cofactor case is the specialization \\(f=1\\).

This extension is useful for wider-gap prime tuples, multi-endpoint complementary families, and higher-dimensional owner masks.

### 17.3 Square, cube, and species transitions

T4's cubic cutoff supplies the semiprime regime

\\[ q^3>X. \\]

Earlier factor-depth regimes can be classified by Exact Species, including squares, cubes, higher prime powers, and mixed composites.

This suggests a layered arithmetic engine in which each species has an exact cofactor parameterization and its own modular exclusion rules.

The full species-aware cofactor recurrence is a research extension.

### 17.4 Exponential and Ray phase relationships

The forbidden condition

\\[ p\equiv\pm2q^{-1}\pmod\ell \\]

is itself a modular phase condition.

If the cofactors are explored through a structured arithmetic Ray

\\[ p_t=a+tL, \\]

or through an exponent-indexed modular orbit, the forbidden cofactor class can be translated into conditions on the Ray parameter.

Such representations can support compressed searches through arithmetic progressions or multiplicative-order cycles.

The required modular conversion laws are universal; their application to prime-cofactor occupancy bounds is an additional research direction.

### 17.5 Generating-function representation

For a finite prime-cofactor candidate population \\(\mathcal C\\), define

\\[ \boxed{ P\_{\mathcal C}(z)=\sum\_{p\in\mathcal C}z^p. } \\]

Reduction of exponents modulo \\(\ell\\) groups the cofactors by their residue classes.

The forbidden-class occupancy \\(M\_\ell\\) is the coefficient sum corresponding to the selected residue.

This supplies another exact algebraic representation of T5's finite cofactor counts, potentially useful for polynomial modular arithmetic, residue transforms, and independent computational verification.

## 18. What a proof-facing T5 API would expose

The October 6 checkpoint proposed four read-only computational interfaces.

| Operation                      | Input                                       | Output                                                       |
| ------------------------------ | ------------------------------------------- | ------------------------------------------------------------ |
| `cofactor_forbidden_residue`   | \\(q,\ell,\\) orientation                   | Inverse of \\(q\\), forbidden cofactor phase                 |
| `cofactor_local_J`             | \\(\ell,C\_-,M\_\ell\\)                     | Exact signed local discrepancy                               |
| `cofactor_E_step`              | Previous \\(A,B,\mathcal E\\), stage counts | Updated products, local \\(J\\), cumulative \\(\mathcal E\\) |
| PrefixMask/rank cofactor query | Physical cofactor interval, residue mask    | Exact candidate/occupancy count                              |

These were proposed specialized T5 API extensions. The later general FiberSpace native API expanded substantially, while a dedicated T5 service surface remains a separate integration item in the source material reviewed here.

A proof-facing computation would be able to output a certificate containing the stage prime, earlier-prime residue, cofactor interval, exact removed count, signed correction, updated products, and final survivor count.

Lean could then verify the recurrence and cardinality bridge.

## 19. The remaining mathematical problem: bounding \\(M\_\ell\\)

The most important research target emerging from T5 is

\\[ \boxed{ M\_\ell= \\#\\{p\in\mathcal C\_-: p\equiv r\_\ell\pmod\ell\\}. } \\]

This is an exact finite prime-cofactor occupancy count in one selected arithmetic progression.

Once \\(M\_\ell\\) is controlled, the local discrepancy is controlled:

\\[ \boxed{ J\_\ell=C\_--(\ell-1)M\_\ell. } \\]

And once the local \\(J\_\ell\\) values are bounded, the cumulative discrepancy is controlled through

\\[ \boxed{ \mathcal E_k = \sum\_{i=1}^k B\_{i-1}J_i \prod\_{r=i+1}^{k}(\ell_r-2). } \\]

The research paths already identified include exact PrefixMask/rank interval decomposition, finite CRT residue intersections, ordered prime-cofactor ownership, sliding-prefix bounds, finite Bonferroni counts, and species-aware refinements.

A particularly useful target is a deterministic bound

\\[ \boxed{ M\_\ell \le \frac{C\_-}{\ell-1} + \eta\_\ell, } \\]

where \\(\eta\_\ell\\) is an explicit integer or rational correction derived from the actual finite cofactor geometry.

Then

\\[ \boxed{ J\_\ell\ge-(\ell-1)\eta\_\ell. } \\]

Substituting this into the cumulative telescope yields an explicit lower bound for \\(\mathcal E_k\\), and therefore a lower bound for the surviving prime-cofactor population.

This is the direct bridge to a strict twin-pair capacity inequality.

## 20. Consolidated mathematical status

| Result                                        | Arithmetic scope                                                   | Status                          |
| --------------------------------------------- | ------------------------------------------------------------------ | ------------------------------- |
| Two forbidden raw twin-pair phases            | Every eligible external odd prime                                  | Universal theorem               |
| Raw local capacity \\((q-2)/q\\)              | Every complete prime-modulus period                                | Universal theorem               |
| Cube-cutoff semiprime reduction               | Every \\(q^3>X\\) proper first-owner endpoint                      | Universal theorem               |
| Unique mod-3 rail orientation                 | Every prime pair \\(q,p>3\\)                                       | Universal theorem               |
| Cofactor forbidden residue                    | Every \\(5\le\ell\<q\\) with eligible prime cofactor               | Universal theorem               |
| Cofactor capacity \\((\ell-2)/(\ell-1)\\)     | Every nonzero cofactor residue system                              | Universal theorem               |
| Local signed \\(J\_\ell\\) identity           | Every valid integer stage                                          | Lean-audited universal identity |
| Cumulative \\(\mathcal E\\) recurrence        | Every finite sequence of stages                                    | Lean-audited universal identity |
| Closed-form discrepancy telescope             | Every finite sequence of stages                                    | Universal derived identity      |
| Phase-sum balance \\(\sum_rJ_r=0\\)           | Every complete nonzero phase family                                | Universal derived identity      |
| Cumulative survivor lower-bound implication   | Every finite stage sequence with specified \\(J\\)-bounds          | Universal derived implication   |
| T4 structural rail reduction                  | Exact 5M baseline; randomized through 10B                          | Finite-exact validation         |
| T5 cofactor inverse-phase cross-check         | 5,528 recorded rows                                                | Finite-exact, zero mismatches   |
| T5 direct Lean audit                          | Local \\(J\\), cumulative \\(\mathcal E\\), rational decomposition | Compiled                        |
| Reusable full T5 cofactor-mask carrier        | Physical sets, all masks, rail bijection                           | Proposed module                 |
| Uniform finite prime-cofactor occupancy bound | Arbitrary eligible stage/window                                    | Active theorem target           |
| Global strict twin-prime capacity             | Arbitrarily distant physical \\(+2\\) windows                      | Project closure target          |

## 21. The significance of T5 for 5UP

T5 is a mathematical reduction with three especially useful properties.

First, it transforms a paired composite obstruction into a one-dimensional prime-cofactor rail.

\\[ \boxed{ \text{late proper stage-}q\text{ endpoint} \longrightarrow qp,\quad p\text{ prime}. } \\]

Second, it transforms each earlier-prime obstruction into one forbidden nonzero cofactor phase.

\\[ \boxed{ p\equiv\pm2q^{-1}\pmod\ell. } \\]

Third, it transforms cumulative finite-window deviation into an exact integer recurrence.

\\[ \boxed{ \mathcal E\_{\rm new} = (\ell-2)\mathcal E\_{\rm old} + B\_{\rm old}J\_\ell. } \\]

The resulting proof architecture is

\\[ \boxed{ \text{Prime-cofactor rail} \rightarrow \text{Unique modular exclusion} \rightarrow \text{Finite occupancy }M\_\ell \rightarrow \text{Signed }J\_\ell \rightarrow \text{Cumulative }\mathcal E \rightarrow \text{Survivor capacity}. } \\]

The mathematical identities hold over the full infinite arithmetic domains specified by their hypotheses. The source checkpoint records successful compilation of the core recurrence and extensive exact finite validation through billion-scale research windows.

The remaining development is concentrated on the arithmetic distribution of prime cofactors among the selected forbidden residue classes. That concentration makes T5 particularly useful: it gives the project a precise target for converting the accumulated Flicker and owner-geometry results into a deterministic capacity theorem.

The primary source is the [Twin-Flicker T1–T5 Cofactor-Space and Lean Kernel Checkpoint](https://drive.google.com/file/d/1OK-4sdVPOQBfNUA9aTguFOUSc3ZCf1ME/view?utm_source=chatgpt.com). The related compiled-audit instructions are in [README — Flicker T5 Kernel Audit](https://drive.google.com/file/d/1aDqkCKBgDKmUKbmhh71QT70jiKRlYrZf/view?utm_source=chatgpt.com), and the broader capacity integration is in the [HPC Flicker Capacity and C4 Accepted Checkpoint](https://drive.google.com/file/d/1xFNjPGw1ktp8Nkp5xDOe5hxtz4AlsxPI/view?utm_source=chatgpt.com).

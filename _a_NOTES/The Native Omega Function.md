# The Native Omega Function in 5UP / FiberSpace

The native Omega functions are important because they give us an exact arithmetic measurement of the multiplicative structure of every integer. They connect prime factorization, PrimeEX, Exact Species, LPF ownership, and the physical MUR geometry.

The current Track F source actually defines two related functions:

- `omega5UP n` — the number of distinct prime factors of \\(n\\).
- `bigOmega5UP n` — the total number of prime factors of \\(n\\), counting multiplicity.

The second function, \\(\Omega(n)\\), is especially useful for our Goldbach work because it can identify a prime–prime MUR product with a single exact arithmetic condition.

## 1. The native definitions

Every integer \\(n\ge2\\) has a unique prime factorization

\\[ n=\prod\_{p\mid n}p^{e_p}, \\]

where \\(e_p=v_p(n)\\) is the exact exponent of prime \\(p\\).

Our native functions are

\\[ \boxed{\omega_5(n)=\\#\\{p:p\text{ prime},\ p\mid n\\}} \\]

and

\\[ \boxed{\Omega_5(n)=\sum\_{\substack{p\mid n\\\p\text{ prime}}}e_p.} \\]

In the Track F Lean kernel, the actual declarations are:

```
def omega5UP (n : ℕ) : ℕ :=
  (nativePrimeSupport n).card

def bigOmega5UP (n : ℕ) : ℕ :=
  Finset.sum (nativePrimeSupport n)
    (fun p => nativeExponentValue n p)
```

Both are in the namespace `FiveUP.TrackF.ExactSpecies`.

The key is that `nativePrimeSupport` supplies the exact distinct prime bases, and `nativeExponentValue` supplies the certified exponent attached to each supported base.

### Example: \\(360\\)

\\[ 360=2^3\cdot3^2\cdot5. \\]

It has three distinct prime factors:

\\[ \boxed{\omega_5(360)=3.} \\]

Its total prime-factor multiplicity is

\\[ \boxed{\Omega_5(360)=3+2+1=6.} \\]

The difference measures its repeated-factor depth.

Define our third native function:

\\[ \boxed{ \xi_5(n)=\operatorname{exponentExcess5UP}(n) =\sum\_{p\mid n}(e_p-1). } \\]

The kernel proves the exact identity

\\[ \boxed{ \Omega_5(n)=\omega_5(n)+\xi_5(n). } \\]

For 360,

\\[ \boxed{6=3+3.} \\]

This identity holds for every natural-number input under the native definitions.

## 2. Why the distinction matters

Consider these examples:

| Integer | Prime factorization     | \\(\omega_5\\) | \\(\Omega_5\\) | Excess \\(\xi_5\\) |
| ------- | ----------------------- | -------------- | -------------- | ------------------ |
| 13      | \\(13\\)                | 1              | 1              | 0                  |
| 15      | \\(3\cdot5\\)           | 2              | 2              | 0                  |
| 25      | \\(5^2\\)               | 1              | 2              | 1                  |
| 30      | \\(2\cdot3\cdot5\\)     | 3              | 3              | 0                  |
| 45      | \\(3^2\cdot5\\)         | 2              | 3              | 1                  |
| 72      | \\(2^3\cdot3^2\\)       | 2              | 5              | 3                  |
| 360     | \\(2^3\cdot3^2\cdot5\\) | 3              | 6              | 3                  |

Three important rules follow.

Prime certification:

\\[ \boxed{ n\ge2:\quad \Omega_5(n)=1 \iff n\text{ is prime}. } \\]

Composite certification:

\\[ \boxed{ n\ge2:\quad \Omega_5(n)\ge2 \iff n\text{ is composite}. } \\]

Squarefree versus repeated factors:

\\[ \boxed{ \xi_5(n)=0 \iff \Omega_5(n)=\omega_5(n) \iff n\text{ is squarefree} } \\]

for \\(n\ge2\\).

Whenever

\\[ \boxed{\Omega_5(n)>\omega_5(n),} \\]

the integer contains at least one repeated prime factor.

These are arithmetic theorems to infinity. The reviewed Track F source includes the native existence, uniqueness, squarefree, repetition, and exponent-excess proofs.

Source: [S06 — Native Prime Support, PrimeEX, Omega, and Exact Species Review](https://drive.google.com/file/d/1cdKwdw_RLQLe0RT7WqdaNDXTbK5lprlt/view?utm_source=chatgpt.com).

## 3. Its most important application: Goldbach as an Omega-two condition

This is where native Omega becomes particularly powerful in MUR.

For even target \\(E=2M\\), write the physical endpoints as

\\[ L=M-R,\qquad U=M+R. \\]

Their product is

\\[ \boxed{ C_M(R)=LU=M^2-R^2. } \\]

The native Omega function is additive under multiplication:

\\[ \boxed{ \Omega_5(ab)=\Omega_5(a)+\Omega_5(b) } \\]

for positive integers \\(a,b\\).

Therefore

\\[ \boxed{ \Omega_5(C_M(R)) = \Omega_5(L)+\Omega_5(U). } \\]

Since both legal physical endpoints are at least 3, each has Omega at least 1.

Consequently,

\\[ \boxed{ \Omega_5(M^2-R^2)=2 \iff L\text{ and }U\text{ are both prime}. } \\]

This is a complete arithmetic equivalence for every legal MUR radius.

It converts the two-endpoint primality condition into a single multiplicative condition on the physical Secant–Parabola product.

### Example: \\(E=62\\)

The same even target, three physical radii

| Radius | Endpoints   | Product                | \\(\Omega_5\\) |
| ------ | ----------- | ---------------------- | -------------- |
| 0      | \\(31+31\\) | \\(31^2\\)             | 2              |
| 12     | \\(19+43\\) | \\(19\cdot43\\)        | 2              |
| 14     | \\(17+45\\) | \\(3^2\cdot5\cdot17\\) | 4              |

At \\(R=0\\) and \\(R=12\\), Omega equals 2, identifying Goldbach witnesses.

At \\(R=14\\), Omega equals 4, identifying a pair with composite occupation.

For the physical radius space \\(\mathcal R_M\\), we therefore have the exact identity

\\[ \boxed{ G(M)= \\#\\{R\in\mathcal R_M: \Omega_5(M^2-R^2)=2\\}. } \\]

This is a useful alternative mathematical definition of the Goldbach witness population.

## 4. Omega is the foundation of our Exact Species classification

Native Omega gives the total factorization depth. Combined with the distinct-prime count \\(\omega_5\\), it separates our principal arithmetic species.

| Native species          | \\(\omega_5\\) | \\(\Omega_5\\)                     | Example                   |
| ----------------------- | -------------- | ---------------------------------- | ------------------------- |
| Prime                   | 1              | 1                                  | \\(7\\)                   |
| Mixed semiprime         | 2              | 2                                  | \\(3\cdot5\\)             |
| Prime square            | 1              | 2                                  | \\(5^2\\)                 |
| Three-factor squarefree | 3              | 3                                  | \\(3\cdot5\cdot7\\)       |
| Squarelike-three        | 2              | 3                                  | \\(3^2\cdot5\\)           |
| Prime cube              | 1              | 3                                  | \\(3^3\\)                 |
| Higher squarefree       | ≥4             | Equal to \\(\omega_5\\)            | \\(2\cdot3\cdot5\cdot7\\) |
| Higher repeated         | Varies         | ≥4 and greater than \\(\omega_5\\) | \\(3^2\cdot5^2\\)         |

These eight active species cover every integer \\(n\ge2\\). The native classifier assigns one unique species label; the full prime/exponent profile supplies finer distinctions within those labels.

### Why this is useful

Suppose we are examining a composite complement \\(c=E-s\\).

If

\\[ \Omega_5(c)=2, \\]

then it belongs to exactly one of two types:

\\[ \boxed{ c=pq\quad(p\ne q) \qquad\text{or}\qquad c=p^2. } \\]

If

\\[ \Omega_5(c)=3, \\]

then the possibilities are:

\\[ \boxed{ pqr,\qquad p^2q,\qquad p^3, } \\]

with the appropriate distinct-prime conventions.

This provides an exact classification before assigning the complement to its LPF owner and physical MUR position.

It also allows our species-counting modules to handle each factorization type with its corresponding combinatorics.

## 5. Omega measures the depth of composite occupation

For a legal MUR radius, define

\\[ \boxed{ d_M(R)=\Omega_5(M^2-R^2)-2. } \\]

Because each endpoint has Omega at least 1,

\\[ d_M(R)\ge0. \\]

This gives a particularly useful interpretation:

- \\(d_M(R)=0\\): the radius is a Goldbach witness.
- \\(d_M(R)=1\\): the pair has one additional prime factor beyond the prime–prime baseline.
- \\(d_M(R)\ge2\\): the pair has greater multiplicative depth.

The depth has the exact decomposition

\\[ \boxed{ d_M(R)= \bigl(\Omega_5(L)-1\bigr) + \bigl(\Omega_5(U)-1\bigr). } \\]

So it tells us how much multiplicative complexity is carried by the two endpoints collectively.

### Turning depth into an exact obstruction count

Define the indicator

\\[ b_M(R)=\min(1,d_M(R)). \\]

Then

\\[ b_M(R)= \begin{cases} 0,&\text{prime–prime pair},\\\ 1,&\text{composite-containing pair}. \end{cases} \\]

Consequently,

\\[ \boxed{ |\mathcal R_M|-G(M) = \sum\_{R\in\mathcal R_M} \min(1,d_M(R)). } \\]

This counts each blocked physical radius exactly once.

There is also the useful inequality

\\[ \boxed{ |\mathcal R_M|-G(M) \le \sum\_{R\in\mathcal R_M}d_M(R). } \\]

The right side measures total multiplicative depth above the witness baseline. The left side measures distinct blocked physical positions.

Their exact difference is

\\[ \boxed{ \sum\_{\substack{R\in\mathcal R_M\\\d_M(R)>0}} (d_M(R)-1). } \\]

That is a natural Omega-depth excess ledger.

It is useful for species occupancy, composite-capacity estimates, and comparisons with our first-owner and overlap ledgers.

One distinction is important: Omega counts prime factors with multiplicity, while the physical obstruction-stage count records distinct proper prime generators. Both quantities are preserved as separate exact coordinates.

## 6. Omega provides universal bounds on possible species

This is another major benefit.

Every prime factor of \\(n\ge2\\) is at least 2. Since \\(\Omega_5(n)\\) counts all factors with multiplicity,

\\[ \boxed{ 2^{\Omega_5(n)}\le n. } \\]

For odd \\(n\ge3\\), every prime factor is at least 3, giving the stronger bound

\\[ \boxed{ 3^{\Omega_5(n)}\le n. } \\]

More generally, if the least prime factor is \\(p\\),

\\[ \boxed{ p^{\Omega_5(n)}\le n. } \\]

These are universal arithmetic inequalities.

### The cubic cutoff

Suppose every prime factor of \\(n\\) is at least \\(B\ge2\\), and

\\[ n\<B^3. \\]

Then

\\[ \boxed{\Omega_5(n)\le2.} \\]

For \\(n\ge2\\), this restricts the actual species to a prime, a prime square, or a mixed semiprime.

This is especially useful in our Track F and Track A work because it lets a height or cofactor boundary eliminate entire higher-depth species families from a particular interval.

The general height bound is

\\[ \boxed{ n\le H,\quad\operatorname{LPF}(n)\ge B \quad\Longrightarrow\quad \Omega_5(n)\le\lfloor\log_B H\rfloor. } \\]

It gives an exact finite limit on species depth at every numerical height.

## 7. Why native Omega is useful specifically for our proof architecture

There are five particularly important applications.

First: certifying prime–prime witnesses. The condition \\(\Omega_5(M^2-R^2)=2\\) directly identifies the PP species in the physical MUR parabola.

Second: organizing composite obstruction capacity. Omega determines total multiplicative depth, while \\(\omega_5\\), LPF, GPF, and the exponent profile refine that depth into actual composite species and owner classes.

Third: constructing exact species bounds. The inequalities involving \\(2^{\Omega}\\), \\(3^{\Omega}\\), and \\(\operatorname{LPF}(n)^{\Omega}\\) establish the activation heights of higher-factor species, allowing their contributions to be treated by exact numerical bands.

Fourth: integrating PrimeEX. The native exponent value agrees with the certified PrimeEX prime-power depth. This connects our old modular/exponential architecture to the current Track F species definitions.

Fifth: building an alternative physical closure interface. Instead of expressing witness survival solely through the first-owner obstruction union, we can express it through the exact Omega-two population:

\\[ \boxed{ G(M)>0 \iff \exists R\in\mathcal R_M,\  \Omega_5(M^2-R^2)=2. } \\]

Both sides are exact characterizations of the same physical witness population.

### The corresponding Lean work

The reviewed source includes these theorem names:

- `bigOmega5UP_eq_omega5UP_add_exponentExcess5UP`
- `exponentExcess5UP_eq_zero_iff_squarefree`
- `omega5UP_lt_bigOmega5UP_iff_repeated`
- `s5r7_native_product_depth`
- `s5r7_native_depth_two_iff_witness`
- `s5r7_native_depth_two_iff_species`
- `s5r7_native_depth_two_card_eq_goldbach`

The `s5r7` results explicitly connect native Omega, the original V56 physical witness carrier, the parabola product, and Goldbach cardinality for every \\(M\ge3\\).

These are accepted source-level theorem interfaces with full-domain arithmetic hypotheses. The S06 checkpoint additionally records 377,633/377,633 successful bounded arithmetic checks, covering its declared factorization, PrimeEX, species, and physical MUR test domains.

Sources: [K08 — Native Omega and Track F Exact Species Theorems](https://drive.google.com/file/d/1Il_b1xdQW3P6_FW07549k3DBQ89_rzH_/view?utm_source=chatgpt.com) and [Native Parabola–Omega–Owner Lean Bridge](https://drive.google.com/file/d/10B3bDeEDaQxIoXR-sKfpT2GmYhH6JWw5/view?utm_source=chatgpt.com).

## 8. What I consider its greatest mathematical value

For our project, the most useful distinction is between counting how many prime divisors strike a candidate and measuring how many prime factors its actual endpoints contain.

LPF ownership tells us which prime stage first blocks a candidate.

The modular signature tells us where that obstruction occurs.

Exact Species tells us what composite structure occupies that position.

Native Omega tells us the total multiplicative depth of that structure.

And MUR tells us how that structure participates in an even complementary pair.

These coordinates combine in one exact identity:

\\[ \boxed{ \Omega_5(M^2-R^2) = \Omega_5(M-R)+\Omega_5(M+R). } \\]

Its witness boundary is

\\[ \boxed{ \Omega_5(M^2-R^2)=2. } \\]

Its composite-occupation boundary is

\\[ \boxed{ \Omega_5(M^2-R^2)\ge3. } \\]

That makes native Omega one of our fundamental bridges between multiplicative number theory and additive Goldbach geometry. It gives the project a single exact arithmetic classifier for physical witnesses, as well as a systematic way to organize and bound the composite species occupying the remaining radii.

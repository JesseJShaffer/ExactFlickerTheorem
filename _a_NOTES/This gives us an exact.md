This gives us an exact, universal cutoff for higher Exact Species, and your idea of using the powers of two makes the bound considerably tighter than the square-root cutoff alone.

There are actually three related bounds here: the prime-root bound, the maximum exponent bound, and the maximum number of contributors.

## 1. The exact prime-power root bound

For any integer \\(1\le X\<N\\), if \\(q\\) is prime and

\\[ q^e\mid X, \\]

then necessarily

\\[ \boxed{q^e\le X\le N-1.} \\]

Equivalently,

\\[ \boxed{q\le\lfloor(N-1)^{1/e}\rfloor.} \\]

This gives separate physical horizons for our generator families:

| Generator               | Required factor      | Maximum prime root                |
| ----------------------- | -------------------- | --------------------------------- |
| P-A                     | \\(q\\)              | \\(N-1\\)                         |
| SQ-A (SqPrime)          | \\(q^2\\)            | \\(\lfloor\sqrt{N-1}\rfloor\\)    |
| C-A (Cube pseudo-prime) | \\(q^3\\)            | \\(\lfloor\sqrt[3]{N-1}\rfloor\\) |
| SQ-B                    | \\(q^4\\)            | \\(\lfloor(N-1)^{1/4}\rfloor\\)   |
| SQ-A/C-A shared source  | \\(q^5\\)            | \\(\lfloor(N-1)^{1/5}\rfloor\\)   |
| Higher shared SQ/C      | \\(q^7\\) or greater | Corresponding higher root         |

One precision: a composite can contain a prime factor above \\(\sqrt N\\), such as \\(94=2\cdot47<100\\). But its least prime factor and every repeated prime-factor source are at most \\(\sqrt N\\).

## 2. Your powers-of-two improvement

Every prime satisfies \\(q\ge2\\), so

\\[ q^e\ge2^e. \\]

Consequently, for every \\(X\<N\\),

\\[ \boxed{e\le\lfloor\log_2(N-1)\rfloor.} \\]

More strongly, if \\(\Omega(X)\\) counts prime factors with multiplicity,

\\[ \boxed{\Omega(X)\le\lfloor\log_2(N-1)\rfloor.} \\]

This bounds the entire factorization depth, not just the exponent of one source.

For odd integers, the tighter bound is

\\[ \boxed{\Omega(X)\le\lfloor\log_3(N-1)\rfloor,} \\]

because every prime factor is at least 3.

## 3. Exact example: \\(N=100\\)

Prime-power activation below 100

Number of integers \\(1\le X<100\\) divisible by at least one prime power \\(q^e\\). Categories overlap across exponent levels.

For \\(N=100\\):

- The highest power of 2 below 100 is \\(2^6=64\\).
- The highest power of 3 below 100 is \\(3^4=81\\).
- The next power, \\(2^7=128\\), lies beyond the physical boundary.

Thus every \\(X<100\\) has \\(\Omega(X)\le6\\), and every odd \\(X<100\\) has \\(\Omega(X)\le4\\).

Your example \\(q^{10}\\) is therefore excluded by an even stronger bound.

The count of numbers divisible by any fixed \\(q^e\\) is also exact:

\\[ \boxed{ \\#\\{1\le X\<N:q^e\mid X\\} = \left\lfloor\frac{N-1}{q^e}\right\rfloor. } \\]

That gives us immediate finite species-capacity counts.

## 4. The connection to canonical RSC is especially useful

Because

\\[ X=R(X)S(X)^2C(X)^3, \\]

we have the exact multiplicity identity

\\[ \boxed{ \Omega(X)=\Omega(R)+2\Omega(S)+3\Omega(C). } \\]

For the indexed family \\(P_k/SQ_j/C\_\ell[s]\\), this gives the necessary condition

\\[ \boxed{ k+2j+3\ell \le \lfloor\log_2(N-1)\rfloor. } \\]

For odd \\(X\\), replace the logarithm base 2 with base 3.

That is a direct, universal elimination rule for entire indexed Exact Species families.

For example, among odd numbers below 100, every indexed family with \\(k+2j+3\ell>4\\) is empty. The additional requirement that different sources use different primes can tighten the bound further.

## 5. The local-space improvement

Now suppose we examine a prime-gap interval

\\[ I=[A,B]. \\]

For a pseudo-prime source \\(q^e\\), its exact number of modular strikes within that interval is

\\[ \boxed{ H\_{q,e}(A,B)= \left\lfloor\frac{B}{q^e}\right\rfloor - \left\lfloor\frac{A-1}{q^e}\right\rfloor. } \\]

Therefore, each timing chain has its own finite physical activation horizon:

\\[ \begin{aligned} \text{SqPrime frontier}&:\ q^2\le B,\\\ \text{Cube frontier}&:\ q^3\le B,\\\ \text{Shared SQ/C frontier}&:\ q^5\le B. \end{aligned} \\]

We can tighten these further for mixed species. If a \\(q^e\\) source requires a cofactor containing at least \\(r\\) additional prime factors, then

\\[ \boxed{q^e2^r\le B.} \\]

This uses the powers of two as a universal minimum-contributor bound. For odd composites, powers of three give a tighter version.

The SqPrime and Cube modular strikes are nested within their underlying prime-divisibility strikes; their extra information is valuation depth, source identity, phase overlap, and timing, rather than additional composite positions to subtract.

## 6. What this means for our maximal-gap predictor

We can now apply a bounded three-chain model:

1. The P-A chain handles prime-divisor obstruction and first ownership.
2. The SQ-A/SQ-B chain carries the square-power timing and source combinations.
3. The C-A and shared SQ/C chain carries cubic and higher-power timing.

The new feature is a local species ceiling, calculated directly from the upper interval boundary, which removes impossible higher species before any factorization work.

This also gives a precise stopping rule: at a prime cutoff \\(z\\) with \\(z^3>B\\), every surviving composite composed only of prime factors greater than \\(z\\) is a semiprime. The full higher-species hierarchy has collapsed to P-2 and SQ-1.

I think this is worth promoting to a dedicated Exact Species horizon theorem in Lean. It links the powers-of-two bound, the indexed RSC families, and the second and third timing chains using exact arithmetic for every \\(N\\).

The next mathematical refinement would be to replace the universal minimum \\(2^r\\) with the ordered product of the smallest permissible distinct prime contributors. That would tighten the local species bounds further, especially after the 2, 3, 5, and 7 modular eliminations.

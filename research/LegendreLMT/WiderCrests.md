# The signed block margin at shell-index ratio 1.09

The variational period-30030 bank extends this block estimate to shell-index ratio 1.08. [Exact variational comparison](CrestVariation.md)

Every sufficiently large block \(X\le N<\lfloor 1.09X\rfloor\) contains a shell with \(M_N>0\). In the normalization \(\sum N/\log(N+1)\), the lower limit of the net block margin is at least \(0.01080335\). This is a paper theorem with a rational certificate. Its proof uses factorial valuations, monotonicity of the prime-power prefix, and the block species estimate. [Certificate](receipt_crests.json) · [Block species estimate](BlockEstimate.md)

| Period | Range of crest \(w\) | First correction \(j>1\) | Shell-index ratio certified here | Lower bound on normalized block margin |
|---:|---:|---:|---:|---:|
| 30 | \([0,1]\) | 6 | 1.16 | 0.01020407 |
| 210 | \([0,2]\) | 10 | 1.11 | 0.00832340 |
| 2310 | \([0,29/12]\) | 13 | 1.09 | 0.01080335 |

The period-2310 dyadic lower bound is \(0.59560875\). The original period-30 estimate used only the prefix through cofactor 5 and gave a positive bound at ratio 1.19. The numbers in this table certify particular ratios. [Original estimate](BlockEstimate.md) · [Exact outward-rounded calculations](crest_comparison.py)

The first correction has sign \(-1\) at 6 and 10 in the first two banks and \(+1\) at 13 in the third. The block improvement uses the complete signed projection.

## Factorial weights

Choose rational coefficients \(b_d\) on the divisors of \(W\), with \(b_1=1,\ \sum b_d/d=0\). Define
\[
w(j)=\sum_{d\mid W}b_d\lfloor j/d\rfloor,\quad
F_W(x)=\sum_{d\mid W}b_d\log(\lfloor x/d\rfloor!),\quad
A_W=-\sum_{d\mid W}b_d\log(d)/d .
\]
The first condition normalizes the prime contribution. The second makes \(w\) periodic and gives \(F_W(x)=A_Wx+O_W(\log(2x))\). Multiplying all weights by the common denominator realizes an integer factorial ratio. For \(W=210\) twice the weights on \(1,2,3,5,6,7,21,42,105,210\) are \(2,-2,-2,-2,2,-2,1,-1,-1,1\). For 2310 the denominator is 48. The verifier contains every numerator, verifies the reciprocal balance exactly, and enumerates the full period. Numerical linear programming supplied candidate weights only. The certificate has no numerical optimization dependency. [Coefficient tables](crest_comparison.py)

Merely enlarging the alphabet while retaining a binary crest has a precise limitation. For squarefree \(W\), \(\Delta w(j)=\sum_{d\mid W,\ d\mid j}b_d\) depends only on the active subset of primes dividing \(j\). Fix \(\Delta w(1)=1\), and scan one period starting at height zero. On the first occurrence of each new subset, the binary-height condition permits just the jumps \(-w(j-1)\) and \(1-w(j-1)\). On all later occurrences its jump is forced. Require the terminal height to be zero. This exhaustive recursion gives three jump tables for each of \(W=30,210,2310\), with first corrections at 2, 3, and 6. Every divisor bank is included in this classification, and each table determines a divisor bank by inversion on subsets. Allowing intermediate rational heights gives the two wider crests in the table. [Finite classification](receipt_crests.json)

## The prefix estimate

Let \(\psi(x)=\sum_{p^k\le x}\log p\) and \(A=A_{30}\). Suppose known normalized prefix bounds are
\[
\ell\le\liminf_{x\to\infty}\frac{\psi(x)}{Ax}
\le\limsup_{x\to\infty}\frac{\psi(x)}{Ax}\le u.
\]
Start at \((1,6/5)\). For a fixed \(J\) put \(r_j=1-w(j)\) and \(P_j(x)=\psi(x/j)/(Ax)\). Factoring the factorials shows that \((\psi(x)-F_W(x))/(Ax)\) is the sum of \(r_j\) times the scaled prime-power mass with \(j=\lfloor x/p^k\rfloor\). The mass at cofactor \(j\le J\) is exactly \(P_j-P_{j+1}\). The remaining mass is \(P_{J+1}\), and its weight is between \(r_{\min}\) and \(r_{\max}\) over a period.

Choose any subsequential joint limit of \(P_1,\ldots,P_{J+1}\) (these are bounded). Its coordinates decrease and satisfy \(\ell/j\le P_j\le u/j\). A lower bound for the signed sum follows by putting weight \(r_{\min}\) on the remaining mass, and an upper bound by putting \(r_{\max}\) there. Introduce \(r_0=0\) and define \(r_{J+1}\) accordingly. At height \(t>0\), let \(k\) be the number of coordinates with \(P_j\ge t\). Each \(P_j\) is the length of the interval \(0<t\le P_j\), so the weighted sum of successive differences is exactly the integral of \(r_k\). Outside the finitely many endpoints,
\[
\min(J+1,\lfloor\ell/t\rfloor)\le k\le
\min(J+1,\lfloor u/t\rfloor).
\]
For the lower bound take the least of the permitted weights and for the upper take the greatest. The integration partitions at the rational breakpoints \(0,\ell/j,u/j\) for \(1\le j\le J+1\). This is a finite rational sum. Add an enclosure of \(A_W/A\), then intersect with the preceding envelope. The resulting bounds apply to every subsequential limit of the original prefix. The upper and lower endpoints are rounded outwards at each step.

With \(J=420\) and 16 iterations performed separately for each bank, the certified envelopes in units of \(A\) are

| \(W\) | \(\ell\) | \(u\) |
|---:|---:|---:|
| 30 | 1.00143137 | 1.16855237 |
| 210 | 1.02649982 | 1.14484281 |
| 2310 | 1.03693943 | 1.13442307 |

Prime powers \(k\ge2\) have \(o(x)\) weight in a full prefix, so \(\vartheta\) has the same envelopes. Insert the bounds \(A\ell,Au\) in the block estimate with \(\lambda=c^2\) and \(\eta=2I+J_{\rm quad}<0.306750\). The lower bound is
\[
A\,\frac{\ell\lambda-u-(u\lambda-\ell)\eta}{\lambda-1}.
\]
The code prices each coefficient with rational logarithm enclosures and rounds down the final result. This establishes the claimed existence inside every sufficiently large block. The positive margin is an aggregate over those physical shells. [Rational verifier](crest_comparison.py)

## Moving the first correction to an arbitrary cofactor

There is also an exact construction for any finite requested cutoff \(K\). Write \(a_j=\Delta w_{30}(j)\) and define \(\gamma_1=1,\ \gamma_n=-\sum_{d\mid n,\ d<n}\gamma_d a_{n/d}\) for \(2\le n\le K\). The combined factorial projection \(\sum_{d\le K}\gamma_d F_{30}(x/d)\) has jump \(\sum_{d\mid j,\ d\le K}\gamma_d a_{j/d}\). It equals 1 at \(j=1\) and zero at every \(2\le j\le K\), by the recursion. Its crest has period dividing \(30\operatorname{lcm}\{d:\gamma_d\ne0\}\). For \(K=6\) this is simply \(F_{30}(x)+F_{30}(x/6)\). For \(K=30\) the first remaining correction is at 31. A growing-\(K\) pointwise argument must also control the resulting coefficients, powered error and signed tail. [Computed recursions](receipt_crests.json) · [Pointwise signed tail](FactorialPhase.md)

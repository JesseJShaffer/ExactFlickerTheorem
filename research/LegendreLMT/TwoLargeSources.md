# Two large prime factors on one prescribed square shell

Let \(L=N^2,\ U=N^2+2N,\ k!\le N<(k+1)!,\ h=1+\lfloor\sqrt{k}\rfloor,\ Y=\lfloor N/h\rfloor\).
Let \(B_N\) count ordered triples \((t,p,q)\) of positive integers with \(p,q\) prime, \(p,q>Y\), and \(L<tpq\le U\). A square has one ordering. Distinct factors have two. The following bound holds on each prescribed shell, with absolute implied constants, for all sufficiently large \(N\):

\[
B_N\ll \frac{N(1+\log h)^2}{(\log N)^2}+N^{99/100}=o(N/\log N).
\]

The exact finite carrier and the two-coordinate majorant are in Lean. The asymptotic inequality below is a paper derivation. Its floor estimate uses rational quotient transport on each clipped coordinate interval. [Finite grid and two-axis majorant](DoubleLargeCofactor.lean)

## Physical quotient and error

We have \(t\le U/(Y+1)^2<2h^2\) for \(N>2\). For fixed \(t\) use the enlarged domain \(Y<p\le P=\lfloor U/(t(Y+1))\rfloor,\ L<tpq\le U\). The second coordinate can now run through the whole physical interval. For integer \(d,e\ge1\) the number of lattice points with \(d\mid p,e\mid q\) equals

\[
A_{d,e}(t)=\sum_{Y/d<v\le P/d}
\left(\left\lfloor\frac{U}{tdev}\right\rfloor-\left\lfloor\frac{L}{tdev}\right\rfloor\right).
\]

For \(P>Y,\ d,e\le N^{1/100}\) we claim, uniformly,
\[
A_{d,e}(t)=\frac{2N}{tde}\log(P/Y)+O(N^{94/100}).
\]
The term from the real quotients uses \(\sum_{Y/d<v\le P/d}1/v=\log(P/Y)+O(d/Y)\) by integral comparison. Its error is \(O(h)\). Each remaining term is a difference of centered fractional parts at the two **specified endpoints**.

For either endpoint \(Z=L,U\), put \(z=Z/(tde)\), \(f(v)=z/v\) and \(\alpha(v)=-z/v^2\). Split the interval into dyadic pieces in \([V,2V]\). Here \(V\gg N/(hd)\) and \(V\ll Nh\). The factorial definition gives \(h\le N^{1/1000}\) eventually. Set \(\lambda=z/(8V^3)\). The rational identities
\[
f(v+r)-f(v)-r\alpha(v)=\frac{zr^2}{v^2(v+r)},\qquad
\alpha(w)-\alpha(v)=\frac{z(w-v)(w+v)}{v^2w^2}
\]
give the remainder bound \(8\lambda r^2\) and the increment bounds \(\lambda(w-v)\le\alpha(w)-\alpha(v)\le32\lambda(w-v)\) on the piece. Also \(N^{-1.03}\ll\lambda\ll N^{-0.96}\) by the bounds on \(d,e,t,V\). [Exact offset and slope identities](DoubleLargeCofactor.lean)

Block the consecutive \(v\)'s into groups of \(B=\lfloor N^{1/3}\rfloor\) and discard the final partial group at cost \(O(B)\). Put \(J=\lfloor N^{1/4}\rfloor,\ D=\lfloor N^{3/20}\rfloor\). At each block's first address \(v\), the \(J+1\) fractional parts of \(j\alpha(v)\), \(0\le j\le J\), give a reduced fraction \(a/q\), \(1\le q\le J\), with \(|\alpha(v)-a/q|\le1/(qJ)\) by the pigeonhole principle. When \(q\ge D\), all phases in the block are within \(\epsilon=8\lambda B^2+B/(DJ)\) of \(f(v)+ra/q\), \(0\le r<B\). Every complete \(q\)-cycle traverses the \(q\) equally spaced fractions once. Hence an interval count differs from its length times \(B\) by \(O(B/q+q)\), and thickening both boundaries by \(\epsilon\) gives an error \(O(B(\epsilon+1/q)+q)\) for the exact phases. The same bound holds for the centered fractional-part sum. For example, sum the shifted uniform fractions on each complete cycle, and charge at most one for each wrap where a fractional part is within \(\epsilon\) of zero. This handles exact integer endpoints too. The total contribution of all \(q\ge D\) blocks is \(O(V(\lambda B^2+B/(DJ)+1/D+J/B))=O(N^{0.935})\).

The slopes on the piece range over an interval of length \(S\le32\lambda V\). For a given \(q<D\) at most \(O(1+qS)\) integer numerators have their \(1/(qJ)\) neighborhood meet this slope interval. Consecutive block-start slopes differ by at least \(\lambda B\). Each such neighborhood therefore captures \(O(1+1/(qJ\lambda B))\) block starts. Charging all phases in those blocks costs at most
\[
O\!\left(BD^2(1+S)+\frac{D}{J}(V+\lambda^{-1})\right)=O(N^{0.93}).
\]
Both bounds apply to the physical quotient on either endpoint. Summation over \(O(\log N)\) pieces proves the stated \(O(N^{0.94})\) floor error. The argument uses rational comparisons, finite rotations and the two endpoint carries.

## Two prime coordinates

Use the kernel's optimal divisor coefficients at \(R=\lfloor N^{1/200}\rfloor\). Their downward-closed support consists of squarefree prime subsets of product \(d\le R\). Extend the coefficients by zero outside it. With \(G=\sum_{d\le R}\mu^2(d)/\varphi(d)\), the kernel gives \(\lambda_1=1\) and \(\sum_{a,b}\lambda_a\lambda_b/[a,b]=1/G\), where \([a,b]\) is the product over the union of their prime labels. The optimal-weight formula also gives \(|\lambda_d|\le d/\varphi(d)\le R\) by dropping the coprimality and size restrictions in the residual sum. The squarefree count up to \(u\) is at least \(\lfloor u\rfloor-u\sum_{m\ge2}m^{-2}\ge u/4-1\). Partial summation, using \(\varphi(d)\le d\), gives \(G\gg\log R\). [Kernel optimal weights](../../Goldbach/Research/PairedContinuation/SelbergLambdaSquaredAndReversePlacementBridge.lean)

The product of the squared divisor sums in \(p,q\) is nonnegative everywhere and equals one on each requested prime pair since \(p,q>Y>R\). Expand it on the enlarged domain. Each term has the exact grid count \(A_{[a,b],[c,d]}(t)\). The four coefficient sums give an absolute error \(O(N^{0.94}R^8)\) per \(t\), since \(\sum|\lambda_d|\le R^2\). The main term is \(2N\log(P/Y)/(tG^2)\). Summing over \(t<2h^2\) costs \(O(N^{0.99})\) in error. The bound \(P/Y\ll h^2/t\) yields \(\sum_{t}\log(P/Y)/t\ll(1+\log h)^2\). Finally \(\log h=O(\log\log N)\), proving the stated little-oh.

## Contribution to the Legendre target

Eventually \((Y+1)^3>U\). Each two-large-factor address therefore occurs with a unique \(t\) and unordered pair, allowing \(p=q\). Each first-power mark has magnitude at most \(\log U\) on the period-30 bank. Any retained subset of the two large marks on those addresses, including the subset left after matching, has total absolute weight at most \(2B_N\log U=o(N)\). For a fixed wider bank multiply by its maximum jump. Consequently the earlier pointwise target can be restricted to the uncharged, unmatched incidences on addresses with **exactly one** factor above \(Y\). The separate \((2F+Q)\log U\) debit still enters that sufficient inequality. The finite replay compares the direct two-coordinate rational sum with its divisor-union expansion and checks archived RSC counts by remaining cofactor. [Prior pointwise reduction](FactorialPhase.md) · [Replay](receipt_reciprocal_shell.json)

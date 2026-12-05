# Weight algebra and the range of the reduction

Let \(X=N^2\), \(Y=N^2+2N\), \(T=N^\beta\), and \(I=(X,Y]\). The statements below are algebraic derivations, with their hypotheses given explicitly. They have not been replayed in Lean.

## Exact GPF buckets and a finite basis for the weights

Take \(T>\max(\sqrt Y,2N,P^+(W))\) and \(T<X\). At a counted address \(n=jq\), the late prime \(q>T\) is the unique prime factor of \(n\) above \(T\), is its actual GPF, and is coprime to \(W\). Since \(j\ge2\), \(n\) is composite. Conversely every composite \(n\in I\) with \(P^+(n)>T\) produces precisely this address. For each exact head-divisor state \(g\mid W\), set
\[
U_g=\sum_{\substack{n\in I,\ n\text{ composite}\\
 P^+(n)>T,\ (n,W)=g}}\log P^+(n).
\]
The coefficient \(a_j=c_{(j,W)}\) with \(c_g=\sum_{d\mid g} b_d\). Because \((n,W)=(j,W)\), \(S_b=\sum_{g\mid W}c_g U_g\). This class does not specify the entire cofactor or its rank. Those coordinates remain available inside the exact bucket. The inverse transformation is \(b_d=\sum_{e\mid d}\mu(d/e)c_e\).

Define \(\rho_g=\varphi(W/g)/W\), the exact frequency of state \(g\) in a complete period, and \(h(g)=\sum_{p\mid g}p\log p/(p-1)\). Then
\[
c_1=1,\qquad \sum_g\rho_g c_g=0,\qquad
 A_b=-\sum_g\rho_g c_g h(g).
\]
Indeed take a uniform residue \(Z\bmod W\). For \(p\mid W\),
\[
\mathbb E[c_{(Z,W)}1_{p\mid Z}]
=\sum_d b_d/\operatorname{lcm}(d,p)
=(1-1/p)\sum_{p\mid d} b_d/d
\]
by the centering constraint. Summing the displayed relation over primes \(p\mid W\) with coefficients \(-p\log p/(p-1)\) yields the claimed drift.

For squarefree \(W\), \(\rho_1/\rho_g=\varphi(g)\). Define \(\lambda_g=-\rho_gc_g/\rho_1\) for \(g>1\). Then \(\sum_{g>1}\lambda_g=1\) and
\[
 S_b=\sum_{g>1}\lambda_g(U_1-\varphi(g)U_g),\qquad
 A_b=\sum_{g>1}\lambda_g\rho_1 h(g).
\]
Thus every normalized rational weight is an affine combination of exact single-state comparisons. The comparison for \(g\) has values \(1,-\varphi(g),0\) on the clear state, state \(g\), and all others. It has rational divisor weights, zero mean and strictly positive drift. Weights with nonpositive values on every hit state form exactly the convex hull of these comparisons. For a single fixed row the largest drift-adjusted slack in this convex family is attained at a vertex. That maximizer may depend on the row.

## Consequence of a certified fixed-weight asymptotic

If \(\Delta\vartheta=2A_bN-S_b+o_b(N)\) is available for a fixed \(b\), then
\[
\liminf_{N\to\infty}(2A_b-S_b(N)/N)
=\liminf_{N\to\infty}\Delta\vartheta/N.
\]
Every fixed certified weight has the same limiting normalized slack. A positive right side implies eventual GAP-L1 for any such weight, after choosing a smaller positive constant. Conversely strict GAP-L1 implies the same positive lower limit. Since each counted prime contributes at most \(\log Y\), the target yields \(\gg N/\log N\) primes in every sufficiently large intersquare interval. It is quantitatively stronger than one prime per interval. The equality does not bound its right side from below.

## Coefficient-uniform errors require an actual norm or a proved schedule

A general restriction on the conductor alone cannot give the background identity with an error uniform over all normalized rational coefficients. At \(W=30\), start with \(b_1=1,b_2=-2\) and add \(t h\), \(t\in\mathbb Q\), where
\[
h_5=5,\quad h_{10}=-10,\quad h_{15}=-15,\quad h_{30}=30
\]
and all other \(h_d=0\). Its mean and drift vanish exactly, since \(1-1-1+1=0\) and \(\log 5-\log 10-\log 15+\log 30=0\). All the resulting normalized weights have the same positive drift \(\log2\).

For each sufficiently large prime \(Q\), put \(N=\lfloor\sqrt{5Q}\rfloor\). The nonsquare integer \(5Q\) lies in \(I\), and \(Q>T>2N\). The coefficient of \(\log Q\) in \(S_h(N)\) is exactly \(a^{(h)}_5=5\), since \(I\) contains just one multiple of \(Q\). Unique prime factorization shows \(S_h(N)\ne0\): exponentiating a zero integral linear combination of logarithms of distinct primes requires every exponent zero. Hence varying \(t\) makes the residual at this fixed row arbitrarily large in magnitude at unchanged conductor, centering and drift. These rows are unbounded in \(N\).

For a single growing family choose increasing primes \(r_k>5\), let \(W_k=30r_k\) and choose arbitrarily large \(Q_k\) as above with \(N_k\ge W_k^{500}\) and \(N_{k+1}>N_k\). The same direction, extended by zero on the extra divisors, still produces \(S_h(N_k)\ne0\). Choose each rational \(t_k\) so that the normalized absolute residual exceeds \(k\) at \(N_k\). Define \(W(N)=W_k\) and use those fixed coefficients for \(N_k\le N<N_{k+1}\). This gives a deterministic family satisfying the conductor restriction eventually and \(A_{W_k}=\log2\), for which the asymptotic reduction with \(o(N)\) fails. The obstruction concerns blanket growing-policy uniformity. It leaves the existential fixed-weight target intact.

## Exact remainder and prime powers

Put \(L_b(z)=\sum_{d\mid W} b_d\log(\lfloor z/d\rfloor!)\) and \(D_u=w(\lfloor Y/u\rfloor)-w(\lfloor X/u\rfloor)\). The factorial prime-power identity gives exactly
\[
 L_b(Y)-L_b(X)=\Delta\vartheta+S_b+\sum_{p\le T,\ e\ge1} D_{p^e}\log p.
\]
Terms with \(p^e>Y\) vanish. Elementary factorial estimates yield
\[
 L_b(Y)-L_b(X)=2A_b N+O(\|b\|_1\log(Y+2))
\]
when \(W\le X\); this follows by evaluating \(\log\lfloor z/d\rfloor!=(z/d)\log(z/d)-z/d+O(\log(Y+2))\) and using centering at both endpoints. Centering also gives \(|w(j)|\le\|b\|_1\) for every \(j\). Hence prime powers of exponent at least three contribute \(O(\|b\|_1 N^{2/3}\log^2 N)\). Prime squares with \(p\le N^{2/3}\) have the same or a better bound. For \(p>N^{2/3}\), write \(n=mp^2\in I\); then \(m=O(N^{2/3})\), and for each \(m\) the eligible \(p\)-interval has length \((\sqrt{Y}-\sqrt X)/\sqrt m<1\), so at most one integer \(p\) is possible. Bound each slot by \(\|b\|_1\log Y\). Thus the higher powers are \(o_b(N)\) at fixed weights. Simple absolute estimates dispose also of \(p\le N^{1-\epsilon}\) at fixed positive \(\epsilon\). A separate middle-prime estimate is needed if the fixed-weight reduction has only been documented conditionally.

## Geometric reference and the remaining prime discrepancy

For each active \(j\ge2\) let \(J_j=(\max(T,X/j),Y/j]\) and \(L_j=|J_j|\). Inactive windows have both mass and length zero. The continuous reference is
\[
\sum_{j\ge2} a_j L_j=\int_X^Y\sum_{2\le j<t/T} a_j/j\,dt
=2N(A_b-1)+O(\|b\|_1N^{\beta-1}).
\]
In fact \(\sum_{j\le K}a_j/j=\sum_{d\mid W}(b_d/d) H_{\lfloor K/d\rfloor}\), which tends to \(A_b\) by centering and the asymptotics of the harmonic numbers. Partial summation and \(|w(k)|\le\|b\|_1\) give a tail bound of order \(\|b\|_1/K\). Integrating this with \(K\asymp X/T\) and deleting the \(j=1\) interval of length \(2N\) gives the displayed estimate.

Therefore the signed prime discrepancy \(D_b=\sum_{j\ge2}a_j(\vartheta(J_j)-L_j)\) is the sole remaining term in this comparison. At fixed coefficients a sufficient target is \(D_b\le(2-\eta)N\) with any fixed \(\eta>0\). The required accuracy is order \(N\) with a strict coefficient margin; asking for \(o(N)\) would be stronger. The prime observations in this late sum are below \(Y/2\).

The hit-state masses admit a physical scaling formula. For \(g>1\),
\[
 U_g=\sum_{X/g<m\le Y/g\,,\ (m,W/g)=1\,,\ P^+(m)>T}\log P^+(m).
\]
Indeed \(n=gm\) and \((n,W)=g\) exactly when \((m,W/g)=1\). The largest prime is inherited from \(m\) since \(T>P^+(W)\). The original integer is then composite automatically. For \(g=1\), the same rough-class mass includes the interval primes, so subtract \(\Delta\vartheta\) to obtain \(U_1\). A natural square interval at scale \(X/g\) has width about \(2N/\sqrt{g}\), while the actual interval here has width \(2N/g\). An induction using just existence of a prime in one previous square interval does not guarantee a prime in this narrower physical subinterval.

## Distributed primorial resets with diverging drift and smaller maximum negative jump

For the primorial of the first k primes, let W denote their product and z the largest head prime. The sharp reset uses c_1=1, c_W=−φ(W) and drift A_sharp=ρ₁h(W). On the family c_g≤0 for g>1 one always has the exact mean absolute jump 2ρ₁. This is the minimum possible for any centered weight with c_1=1, since the positive part has mean at least ρ₁. Thus a different reset shape can preserve the optimal L¹ jump cost.

Partition the k primes into K groups. In increasing prime order assign the next prime to a group currently having the smallest logarithmic product (initially all groups have product one). Write g_i for each resulting group product. At each step the range of the log-products is at most log z: adding an increment of size at most log z to a current minimum preserves that range. In particular,
\[
W^{1/K}/z\ \le g_i\le z W^{1/K}.
\]
Take K≤k so that the populated groups all contain at least one prime. Give each g_i weight 1/K in the exact-gcd contrast mixture above. Then c_{g_i}=−φ(g_i)/K, c_1=1 and all other values are zero. Since h is additive across these disjoint prime blocks,
\[
 A_{\rm blocks}=A_{\rm sharp}/K,\qquad
 \max_g(-c_g)_+\le z W^{1/K}/K.
\]
Select K approximately √(log k). From p_i≥i+1 we obtain ρ₁≥1/(k+1) and log W≥log((k+1)!), and h(W)≥log W. Hence A_blocks grows at least on the order of √(log k). Using Bertrand's bound p_k≤2^k gives log z/log W=O(1/log k). Therefore the biggest reset is at most W^{o(1)}, and the smallest g_i exceeds z eventually. The rule still gives a_j=0 for 2≤j≤z. Each primitive has divisor coefficients b_d=μ(d)−φ(g_i) 1_{g_i|d} μ(d/g_i), so their mixture has norm at most τ(W)+max_i φ(g_i)τ(W) = W^{o(1)}, since τ(W)=2^k. This gives a rigorous smoothing of the sharp reset, a diverging positive drift and a controlled coefficient norm.

At W=30 the common factorial weights yield c_1=+1, c_2=c_3=c_5=0, and c_6=c_10=c_15=c_30=−1. Their primitive mixture has coefficients 1/2,1/4,1/8,1/8 respectively. The preceding L¹ property bounds unweighted full-wave jump variation. The actual late-prime-weighted cost still depends on which exact-gcd cells receive the prime mass.

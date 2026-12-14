# The oriented semiprime receiver across the square seam

Let \(-D\) be a negative fundamental discriminant, \(\chi=\chi_{-D}\), \(Y=D^2,\ A=D^4,\ Z=D^8\). At each physical distinct semiprime \(ab\), retain \(Y<a<b,\ ab\le Z,\ \chi(a^2-1)\ge0,\ \chi(ab)=1\). The first prime \(a\) is its LPF. In a face \(F\), write \(P_F\) for the reciprocal mass of its split–split pairs and \(I_F\) for its inert–inert pairs. Then \(C_F=P_F+I_F,\ T_F=P_F-I_F\). The matched PrimeEX mass on that gate is \(4P_F\). The two disjoint faces below partition that entire carrier.

| Face | LPF | GPF |
|---|---|---|
| Lower triangle | \(D^2<a<D^4\) | \(a<b\le D^4\) |
| Cross | \(D^2<a<D^4\) | \(D^4<b\le\lfloor D^8/a\rfloor<D^6\) |

A prime at \(D^4\) is impossible. LPF and shifted-gate order matter in the triangle. In the cross face, the order is automatic but the reciprocal clip remains. The cross PrimeEX term before this shifted gate counts all split–split pairs, so the oriented split face is a subset of that term.

## Full finite carriers

Both faces individually satisfy \(|T_F|<C_F/3\) on all eight named conductors. On their union \(|T|<0.306C\) throughout. Small-conductor values below are rounding of exact rational sums. Large-conductor intervals are rounded outward. All individual \(P,I,C,T\) enclosures appear in the receipt.

| D | \(T_{\rm lo}/C_{\rm lo}\) | \(T_{\rm cross}/C_{\rm cross}\) | \(T/C\) |
|---:|---:|---:|---:|
| 7 | −0.012920 | +0.006439 | −0.004835 |
| 11 | −0.126971 | −0.112686 | −0.121032 |
| 163 | [−0.1780, 0.1764] | [−0.0910, 0.0892] | [−0.1412, 0.1396] |
| 427 | [−0.1315, 0.1359] | [−0.0795, 0.0830] | [−0.1099, 0.1140] |
| 907 | [−0.1430, 0.1436] | [−0.1210, 0.1214] | [−0.1338, 0.1343] |
| 1,483 | [−0.1591, 0.1580] | [−0.1462, 0.1452] | [−0.1469, 0.1459] |
| 2,683 | [−0.1930, 0.1929] | [−0.1951, 0.1950] | [−0.1833, 0.1832] |
| 5,923 | [−0.3186, 0.3186] | [−0.3321, 0.3321] | [−0.3059, 0.3060] |

At 7 the face signs differ. At 11 both are negative and the lower triangle has larger magnitude. The six large intervals retain zero, leaving their true physical signs undetermined. The shape of a face does not order its signed ratio. Intersecting separate bounds on \(P,I\) with bounds on the unsplit carrier preserves cancellation between the faces.

To replay 7 and 11, perform a segmented prime sieve to \(Z/(\lfloor Y\rfloor+1)\). For each sign let \(B\) be the product of the eligible lower primes \(a\). On each upper GPF panel with the same eligible LPFs, the input coefficient is the integer \(\sum_{a} B/a\). Sum \(1/b\) on the GPF panel by a product tree, multiply by this coefficient, combine the panels and divide by \(B\). In the lower triangle update the LPF prefix strictly after processing the next GPF. This produces exact reduced fractions, with numerator and denominator hashes and rounded-outward values in the receipt. The positive/negative pair counts are 9,425/10,002 and 52,411/53,214 on the two faces of 7. They are 211,645/213,001 and 1,381,032/1,609,832 on the faces of 11.

For the larger \(D\), the elementary prefix now extends through \(64D^2\). We use the same exact prefix and the same seven independent meshes for the two separate faces and the directly enclosed union. On each LPF interval \((l,u]\), the unshifted GPF price is decreasing. Its lower and upper bounds come from the priced intervals at \(u\) and \(l\). The sums of these prices are also bounded by Abel summation on gated LPF prefixes. Beyond the finite prefix, the per-reduced-class error in \(\vartheta(t;D,r)\) is bounded by \(2.072\sqrt{t}\) through \(10^{12}\) and by \(t/(840\log t)\) from \(8\cdot10^9\). Partial summation against \(1/(t\log t)\) supplies the harmonic errors. We also take the valid upper bound on all primes before multiplying the panels. On the same input budget the direct union gives the tighter total ratio at all six larger conductors. For example at 5,923 its absolute ratio bound is 0.305902, while adding the two separate sign enclosures gives 0.324090. The gain from the seam is the independent face certificates and the sharper analytic transfer below. The v4 comparison used a shorter \(8D^2\) exact prefix; the improvement over 0.491 includes this increased arithmetic information. [Bennett–Martin–O’Bryant–Rechnitzer, Theorems 1.2 and 1.9](https://arxiv.org/pdf/1802.00085) · [Rosser–Schoenfeld, Theorem 5](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

## A stronger unconditional implication using the exact LPF prefix

Let \(h_1,h_2\) be the split-prime reciprocal masses on \((D^2,D^4]\) and \((D^4,D^8]\), and \(h=h_1+h_2\). The one-sided condition \(T_F\ge-C_F/2\) is equivalent to \(I_F\le3P_F\). The next three implications have a uniform premise as \(D\to\infty\). Each uses its own face.

| Assumption holding eventually | Consequence |
|---|---|
| \(T_{\rm lo}\ge-C_{\rm lo}/2\) | \(\liminf h_1>0.06176\) |
| \(T_{\rm cross}\ge-C_{\rm cross}/2\) | \(\liminf h>0.09581\) |
| \(T\ge-C/2\) on the full carrier | \(\liminf h>0.07558\) |

These constants improve the earlier 0.0486 implication for the full carrier and give separate suppliers from each face. The stronger cross-only implication requires its premise on the cross face itself. It does not follow from the sign bound on the union.

For odd negative fundamental discriminants, the bad inert residues satisfy \(\chi(r)=\chi(r^2-1)=-1\) and form at most one quarter of the units. The complete quadratic-shift sum over all residues at an odd prime is −1, by counting the solutions of \((r-t)(r+t)=1\). Restricting to units subtracts \(({-1}/p)\), and at least one factor of \(D\) is 3 modulo 4. CRT therefore makes the full shifted sum on units zero. At most half the units have negative shifted sign. Negation switches the unshifted sign, pairing off one half of those as inert. For even negative fundamental discriminants the shifted value at odd primes is zero, so the bad set is empty.

Montgomery–Vaughan Brun–Titchmarsh gives \(\pi_{\rm bad}(t)\le t/[2\log(t/D)]\) for \(t>D\). Partial summation, allowing the lower endpoint error \(O(1/\log D)\), bounds its harmonic mass from \(D^2\) through \(D^w\) by \(\tfrac12\log(w-1)+o(1)\), uniformly for \(2\le w\le4\). Total prime mass there is \(\log(w/2)+o(1)\) by Mertens. Ramified primes divide \(D\), outside the carrier. Thus the gated inert LPF prefix at \(D^w\) has mass at least \((f(w)-h_1)_++o(1)\), where

\[
 f(w)=\log(w/2)-\tfrac12\log(w-1).
\]

The function is increasing for \(w\ge2\). For a GPF of exponent \(v=\log b/\log D\), the LPF cap is \(w=v\) on \(2<v\le4\) and \(w=8-v\) on \(4<v<6\). On the lower face strict order removes at most \(1/b\) from the LPF harmonic sum at that GPF, an \(o(1)\) total diagonal error. Given an upper bound \(x\) on \(h_1\), write \(g_x(w)=(f(w)-x)_+\). Integrate the LPF prefix against **all** GPF primes, and subtract the split GPFs at the maximum price \(g_x(4)\). For \(h_1\le x,\ h_2\le y\), this gives

\[
\begin{aligned}
 I_{\rm lo} &\ge \left(\int_2^4 g_x(v)\,\frac{dv}{v}-xg_x(4)\right)_+ +o(1),\\
 I_{\rm cross} &\ge \left(\int_4^6 g_x(8-v)\,\frac{dv}{v}-yg_x(4)\right)_+ +o(1),\\
 2P_{\rm lo} &\le h_1^2,\qquad P_{\rm cross}\le h_1h_2.
\end{aligned}
\]

These integrals can equally be read as fixed lower sums and passed through Mertens for each panel. This proof preserves the shifted LPF gate on the cheaper-factor order and uses one GPF harmonic measure at its actual exponent. [Montgomery–Vaughan bound, Lemma 11.1](https://math.dartmouth.edu/~carlp/aks041411.pdf#page=35)

For the numeric implications, assume a subsequential upper limit budget \(H\) for the relevant total mass. Partition \(h_1\in[0,H]\) into 512 cells \([u,x]\), so the cross budget is \(y=H-u\). For the triangle-only assertion \(h_2\) is unrestricted and unused. On the two exponent intervals, form monotone lower price sums with 256 subdivisions per unit exponent. Bound all logarithms by outward integer ticks. At the displayed \(H\), the resulting lower bound on \(2(I_F-3P_F)\) is strictly positive in every cell. At a subsequential limit one may use the limiting budgets by continuity of the finite sums. This contradicts the corresponding orientation assumption, including the case \(\liminf h=H\). The constants quantify sufficient implications; their optimization is open.

Under a hypothetical exceptional sequence with \(D,\eta_z\to\infty\), the rough estimates give \(h\ll\eta_z^{-1}+D^{-2}\). The same integrals at \(x=y=0\) give \(\liminf I_{\rm lo}>0.03708,\ \liminf I_{\rm cross}>0.02733,\ \liminf I>0.06442\). Since both split–split masses are \(O(h^2)\), the signed ratio on **each** populated face tends to −1 with error \(O((\eta_z^{-1}+D^{-2})^2)\). The denominator is positive on each face in this hypothetical limit. A uniform orientation gain on either face would require genuinely new sign information.

## The mild-to-strong zero parameter

The exact PrimeEX bounds supply
\[
 T_{PX}^{(1)}=2h_1,\qquad
 T_{PX}^{(2)}=2h_2+2h_1^2+4X+R_3,\qquad
 0\le X\le h_1h_2,\quad 0\le R_3\le2h_1^3.
\]
Hence \(T_{PX}\le2h+2h^2+2h^3\). If the v3 product lower certificate beats \(8e^\gamma/31\) by a uniform positive margin, its lower bound on \(1+T_{PX}\) forces \(h\) positive. In the reverse direction, the upper-face receiver \(h_2\ge(T_{PX}^{(2)}-2h_1^2-2h_1^3)_+/(2+4h_1)\) needs a lower supply on the upper physical face. It gives no such supply when both prime masses vanish.

The v4 statement \(\eta_z L(1,\chi)G_{D^2}\to2e^\gamma\) is conditional on a sequence with both \(D\) and \(\eta_z\) tending to infinity. Its input on rough numbers assumes \(\eta_z\ge10\); equation (26) uses a logarithmic-derivative estimate with an \(O(\log D)\) error. The value \(31/4\) is obtained by equating two leading expressions outside that limiting regime. No new all-conductor interval on either side of \(31/4\) is excluded by these PrimeEX identities and that limit. A quantitative product estimate with explicit uniform error at bounded \(\eta_z\) would be needed for a finite crossing, and a character-specific physical lower supply or comparable zero-repulsion theorem would be needed to rule out \(\eta_z\to\infty\). The published general explicit bound \(\beta_0\le1-40/(\sqrt D\log^2 D)\) implies \(\eta_z\le\sqrt D\log D/40\) for any nontrivial real zero. That conductor-dependent ceiling permits \(\eta_z\to\infty\). [Matomäki–Merikoski, Lemma 2.2 and equation (26)](https://doi.org/10.1093/imrn/rnad069) · [Bennett–Martin–O’Bryant–Rechnitzer, Proposition 1.11](https://arxiv.org/pdf/1802.00085)

There is a stronger finite check for the eight examples. Let \(A(t)=\sum_{n\le t}\chi(n)\). For the conductors 7 and 11 its periodic values are nonnegative and at least one is positive, so the real integral \(L(s,\chi)/s=\int_1^\infty A(t)t^{-s-1}dt\) is positive for every real \(s>0\). For each of the six larger conductors the replay certifies positivity on the entire real interval \(1/2\le s\le1\) from one period. On each exponent cell \([\alpha,\beta]\) of width \(1/128\), integrate positive values of \(A\) using exponent \(\beta\) and negative ones using \(\alpha\). If \(\mu\) is the mean prefix and \(m\le0\) is the minimum of the periodic primitive of \(A-\mu\) starting at \(D\), the remaining integral from \(D\) is at least \(\mu D^{-\beta}/\beta+mD^{-1-\alpha}\), by integration by parts. The algorithm uses outward integer roots and products. Each \(\mu\) is positive and every resulting lower value is positive. The functional equation of the primitive real character maps a real zero in \((0,1/2)\) to one in \((1/2,1)\). Thus none of the eight conductors has a nontrivial real zero. This finite direct verification agrees with the larger published Platt range quoted in the proof of Proposition 1.11. It uses the actual periodic character, independently of the rough semiprime counts.

Run **python3 -B run.py** here for a complete replay. A C++17 integer-prefix accelerator is optional. Its cut is a computational division between a measured prefix and theorem-based analytic panels. The final GPF and LPF horizons are determined by the conductor and reciprocal product clip. The accelerator handles inputs through its explicitly guarded integer range, and Python supports all arithmetic used in the published comparison. No new Lean theorem is claimed.

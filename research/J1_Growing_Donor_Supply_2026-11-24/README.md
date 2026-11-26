# J1 growing donor supply and four-source handoff cap

November 24, 2026 · ExactFlickerTheorem research checkpoint

The previous checkpoint proved a prospective handoff bound on each clipped old-owner group. This step derives an unconditional asymptotic supply on a growing J1 Extremis clip, adapts the cap to that supply, and identifies where a bound on the ambient hull is too large.

## 1. A growing and uniformly populated donor bank

Let \(H=N!\), \(X=(N-1)!/4\), and \(E=H+t\) with \(t\) even and \(2\le t\le\Delta\le X/8\). Set
\[
I=(X/2,3X/4],\qquad z=\lfloor X^{9/40}\rfloor,\qquad
y=\lfloor(\log X)^K\rfloor.
\]
Fix an admissible rail \(r\bmod12\), meaning \(r\) and \(E-r\) are coprime to 6. All constants below are uniform in \(t,r,\Delta\) for sufficiently large \(N\).

**Paper theorem.** Some fixed \(K\) gives \(\gg X/(\log X)^2\) primes \(a\in I\) on rail \(r\) such that
\[
\operatorname{lpf}(E-12-a)\le y,\qquad
\operatorname{lpf}(E-a)>z.
\]
The first condition places the old mirror in a proper old-owner class because \(E-12-a\asymp H\) and \(y^2=o(H)\). The second is the receiving head screen. The same count holds when \(I\) is restricted to any fixed positive fractional subinterval of \(X\) inside this clip, with constants depending on its length fraction.

For placement, \(a>2\Delta\) and the old and new mirrors satisfy, for sufficiently large \(X\),
\[
H-X+\Delta<E-12-a<E-a<H-\Delta.
\]
The common clip therefore includes the first six receiving targets even though their \(+12\) predecessors belong to the prior bitmap. The proof uses an old composite source at each donor. It requires no predecessor witness.

### Receiving lower sieve

Let \(S_{\rm new}\) count prime donors on rail \(r\) whose mirror \(E-a\) clears primes through \(z\). For squarefree \(d\) supported on primes \(5\le\ell\le z\) with \(\ell\nmid E\), divisibility of \(E-a\) by \(d\) gives exactly one reduced prime class modulo \(12d\). A prime \(\ell\mid E\) cannot divide \(E-a\) at a prime donor \(a>z\). The density relative to the base prime class is \(g(d)=1/\varphi(d)\), with
\[
V_E(u)=\prod_{\substack{5\le\ell\le u\\\ell\text{ prime},\ \ell\nmid E}}
\left(1-\frac1{\ell-1}\right).
\]

Bombieri–Vinogradov, applied at the two interval ends with the fixed factor 12 in the modulus, gives total congruence error \(O_A(X/(\log X)^A)\) through \(D=X^{1/2}/(\log X)^B\), with \(B\) chosen sufficiently large in terms of \(A\). One may use the prime-counting form, obtained from the Mangoldt form by removal of prime powers and partial summation. The dimension-one product condition holds uniformly because \(g(\ell)=1/(\ell-1)\) on the included primes and deleting factors only improves the product bound. Since \(\log D/\log z\to20/9>2\), the positive lower linear sieve gives
\[
S_{\rm new}\gg \frac{X}{\log X}V_E(z)\gg \frac{X}{(\log X)^2}.
\]
The final inequality follows by comparison with Mertens' product. The ratio of the factors \(1-1/(\ell-1)\) and \(1-1/\ell\) differs from 1 by \(O(\ell^{-2})\).

### Subtract the donors that also clear the old head

Let \(S_{\rm both}\) count the terms in \(S_{\rm new}\) for which \(E-12-a\) also clears every prime through \(y\). Enlarge the prime donor set to all integers on the rail and impose the necessary additional condition that \(a\) itself clears primes through \(w=X^\eta\), with \(\eta>0\) small and fixed, \(y\le w\le z\). Use the new-mirror screen only through \(w\). For each prime \(5\le\ell\le w\), exclude residues \(0,E\), and also \(E-12\) if \(\ell\le y\). Count distinct residues. They contribute
\[
\nu_{\rm new}(\ell)=|\{0,E\}\bmod\ell|,\qquad
\nu(\ell)=\nu_{\rm new}(\ell)+[\ell\le y,\ \ell\nmid E-12].
\]
The new and old residues differ because \(\ell\nmid12\). A squarefree product \(d\) has \(\nu(d)\) forbidden classes in the frame progression, and counting the frame interval in those classes has error at most \(\nu(d)\). The Brun upper sieve applies with absolute constants since \(\nu(\ell)\le3<\ell\) and \(\sum_{\ell\le u}\nu(\ell)\log(\ell)/\ell\le3\log u+O(1)\). Choose \(\eta\) small enough that its power error is \(O(X^{1/2})\).

The product for \(0,E\) is the ordinary Mertens product times \(V_E(w)\). The added old-residue factor is at most \(1-1/\ell\) whenever that residue adds a class. Hence
\[
S_{\rm both}\ll
\frac{X}{\log w}V_E(w)
\prod_{\substack{5\le\ell\le y\\\ell\text{ prime},\ \ell\nmid E-12}}
(1-1/\ell)
+O(X^{1/2}).
\]
Here \(V_E(w)/V_E(z)\ll\log z/\log w=O(1)\). To bound the old factor uniformly, use
\(\prod_{\ell\mid m}(1-1/\ell)^{-1}\ll\log\log m\), obtained by splitting the prime factors of \(m\) at \(\log m\). The small factors are bounded by Mertens' product and the large factors have bounded total reciprocal sum. Since \(E-12\asymp H=4NX\), the old-residue product is \(O(\log\log X/\log y)=O(1/K)\). Some sufficiently large fixed \(K\) makes the upper bound for \(S_{\rm both}\) less than half the receiving lower bound. Their difference proves the theorem. The proof gives an asymptotic threshold and an existence statement for \(K\).

At \(t=12\), the old target is \(H\). Every prime \(p\le N\) dividing \(H-a\) would divide \(a\), which is a prime larger than \(N\). This rules out old owners through \(N\) at this lag and explains why a larger old-owner palette matters even with a growing bank.

**Inputs.** This is a paper argument using classical analytic sieve theorems. The native kernel still supplies the physical addresses, least-prime-owner partition, guards, and clocks. Lean integration of this analytic input is pending.

- [Bombieri–Vinogradov, Kumchev §5.2](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf)
- [Rosser–Iwaniec lower linear sieve and \(f(s)>0\) for \(s>2\), Kumchev §5.7](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf)
- [Brun's upper sieve, Evertse Theorem 8.5.2 as restated in Chapter 10](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf)
- [Mertens estimates, Hildebrand §3.2](https://eclass.uoa.gr/modules/document/file.php/MATH717/04.%20%CE%92%CE%BF%CE%B7%CE%B8%CE%AE%CE%BC%CE%B1%CF%84%CE%B1/Analytic-number-theory-Hildebrand.pdf)
- [A.7 carrier](https://drive.google.com/file/d/13PWYftozgSM0iKs3wF-a5RN6-eufZYfm/view)

## 2. Exact four-source union on the old-owner hull

A receiving mirror below \(H\) that clears \(z\) has at most four prime factors counted with multiplicity once \((z+1)^5>H\). This holds eventually because \(X^{9/8}/H=X^{1/8}/(4N)\to\infty\). Thus at most four distinct late primes can satisfy both divisibility and the square-onset guard at any one address.

On a group \(G\) with known old owner \(p\le y\), rail and clipped ambient hull, let \(S_q\) be the guarded new strike set for the late prime \(q>z\). All terms use the same old-owner predicate, receiving head screen, and physical hull. The ambient obstruction cap is exactly
\[
U_G^{(4)}
=\sum_{k=1}^4(-1)^{k+1}
  \sum_{\substack{T\ \text{set of late primes}\\ |T|=k}}
  \left|\bigcap_{q\in T}S_q\right|.
\]
For a term \(T\), put \(Q=\prod_{q\in T}q\). The two clock constraints are \(a\equiv E-12\bmod p\) and \(a\equiv E\bmod Q\), together with the mod-12 rail. The physical progression has stride \(12pQ\), and its clip incorporates \(a\le E-\max_{q\in T}q^2\) and the old square onset. The existing kernel has the finite Bonferroni identity and bilateral clipped clocks. Since every blocked actual donor belongs to the ambient union, \(W(E)\ge\sum_G(N_G-U_G^{(4)})_+\) for disjoint groups. This is the four-source counterpart of the previous cubic release bound.

- [Finite Bonferroni and PS10](https://drive.google.com/file/d/1geUFomrBhsL6epX4RlwZATmbua1aR7n7/view)
- [Clipped bilateral clocks](https://drive.google.com/file/d/1F-SWc45lBDC0LzHTIgIjzFLxf2eYJsyW/view)

## 3. Broad ambient hulls saturate even for a fixed old owner

Fix \(p>3\) and an admissible rail. Let the hull length \(L\) be at least \(H/(\log H)^A\) for some fixed \(A\) on the legal growing clip. There is a fixed reduced residue class \(c\bmod M\) for the receiving mirror \(b=E-a\), with \(M=12\prod_{5\le \ell\le p,\ \ell\text{ prime}}\ell\), forcing \(\operatorname{lpf}(b-12)=p\). Require \(b\equiv12\bmod p\), avoid \(0,12\bmod\ell\) for \(5\le\ell<p\), and choose \(b\equiv E-r\bmod12\). These choices are compatible and the old guard holds because \(b-12\asymp H\). The modulus \(M\) is fixed as \(H\) grows.

Count semiprimes \(b=qv\) in the hull with \(q\) prime in \([H^{1/3},H^{2/5}]\) and \(v\) prime in the induced clipped interval, in class \(c q^{-1}\bmod M\). The interval for \(v\) has length \(L/q\), at scale \(H/q\), and relative length at least a fixed negative power of \(\log H\). The prime number theorem in the fixed arithmetic progression, with a logarithmic error of arbitrarily high order, gives \(\gg L/(q\log H)\) choices uniformly in \(q\). Mertens' reciprocal prime sum on the prescribed power interval is bounded below by a positive constant. Each product is counted once, since \(q<\sqrt b<v\). Both factors exceed \(z\), and the smaller is a proper guarded strike. The ambient union therefore has \(\gg L/\log H\) distinct composite addresses.

The two-residue Brun upper sieve on that same hull bounds prime donors with receiving mirrors clearing \(z\) by \(O(L\log\log H/(\log H)^2)\). Indeed its product is the ordinary Mertens product times \(V_E(w)\), and the multiplier from prime divisors of \(E\) is \(O(\log\log H)\). This gives \(U_G^{(4)}>N_G\) eventually for every such hull with fixed \(p\). Exact overlap removal still leaves a zero floor there. This obstruction concerns ambient hulls at a fixed old owner. Narrower hulls and caps conditioned on the actual prime-donor support are separate proof options.

- [Prime number theorem in progressions with arbitrary log-power error, Kedlaya](https://kskedlaya.org/18.785/bombieri.pdf)
- [Mertens estimates, Hildebrand §3.2](https://eclass.uoa.gr/modules/document/file.php/MATH717/04.%20%CE%92%CE%BF%CE%B7%CE%B8%CE%AE%CE%BC%CE%B1%CF%84%CE%B1/Analytic-number-theory-Hildebrand.pdf)

## 4. Finite replay

The replay uses the broad interval \(I\), old check through \(2N\) or the receiving head cutoff, whichever is smaller, and receiving cutoff \(\max(\lfloor X^{9/40}\rfloor,\lfloor H^{1/5}\rfloor)\). The finite cutoff adjustment ensures the four-factor condition on the displayed small anchors. The analytic theorem instead uses \(y=\lfloor(\log X)^K\rfloor\) with some sufficiently large fixed \(K\), and its \(9/40\) receiver cutoff suffices eventually. The replays check the exact arithmetic and physical coverage on small anchors.

| Anchor | Reset width | Tile frames | Positive raw floors | Positive union floors | Minimum union floor |
|---|---:|---:|---:|---:|---:|
| \(8!\) | 120 | 256 | 45/60 | 52/60 | 0 |
| \(9!\) | 120 | 256 | 25/60 | 43/60 | 0 |
| \(10!\) | 120 | 256 | 60/60 | 60/60 | 13 |
| \(10!\) | 720 | 256 | 360/360 | 360/360 | 10 |
| \(11!\) | 120 | 256 | 60/60 | 60/60 | 142 |
| \(11!\) | 120 | 24 | 60/60 | 60/60 | 371 |

The \(9!\) union floor certifies 18 targets beyond the raw-count floor on the same bank and tiles. At \(11!\) with 256-frame tiles the audit counted 1,076 four-source hull incidences across the 60 targets. All reported witnesses are independently checked by trial division. A separate \(9!\) crosscheck matched exact donor and mirror classifications on 17,040 donor/target positions.

Replay with Python 3 and its standard library.

```sh
python3 audit_growing_supply.py 8 --output replay_8_120_256.json
python3 audit_growing_supply.py 9 --output replay_9_120_256.json
python3 audit_growing_supply.py 10 --output replay_10_120_256.json
python3 audit_growing_supply.py 10 --delta 720 --output replay_10_720_256.json
python3 audit_growing_supply.py 11 --output replay_11_120_256.json
python3 audit_growing_supply.py 11 --tile-frames 24 --output replay_11_120_24.json
```

## 5. Remaining J1 statement

On every required legal lag, prove a strict donor-conditioned late cap on a disjoint collection of physical subtiles, or sum their certified release floor with a disjoint retained-witness floor to obtain at least one. The broad-clip theorem supplies actual native donors with small old owners and four-factor receiving mirrors. The broad-hull obstruction shows why aggregate ambient counting for fixed owners cannot consume this supply directly. The new analytic supply theorem concerns the stated Extremis schedule \(2\le t\le\Delta\le X/8\); integration into the full kernel reset schedule and Lean verification remain open.

[Current J1 renewal statement](https://docs.google.com/document/d/1PSX7k28aVNopRPrVL-P3W41CrWflNsFT/edit)

# Dual Cayley triangles and Boolean radius masks

**5UP · Track A arithmetic handoff · 2026-11-05 · v1**

Compare the upper even-target apex with the lower midpoint apex to decode the channel 5 on each physical endpoint. Reflect a single prime rule, intersect its two radius masks, and read the surviving placements before counting.

The witness set is $G=U\cap L$; its elements are physical radii. The geometric addition is the mixed segment with squared length $J=M^2+4r^2=P_+P_-+5r^2$. Its zero modulo $5$, combined with the opposite midpoint leg, identifies precisely which endpoint carries that prime channel. This decoding holds even when both endpoints share the channel.

Read §§1–4 for the geometry and its proof, §5 for the Boolean ledger, and §§6–8 for fixtures, executable arithmetic and the kernel crosswalk. The [companion JSON](./5UP_Dual_Cayley_Triangles_and_Boolean_Radius_Masks_2026-11-05_v1.json) uses the same claim identifiers, plus explicit Boolean expressions, all 25 residue pairs modulo 5, and complete worked-target radius lists.

## 1. The target and its physical radii

### M01 · One radius per unordered placement

*Domain: All integer midpoints M ≥ 2.*

$$
E=2M,\quad S_M=\{0,\ldots,M-2\},\quad p=M+r,\quad s=M-r,\quad W=ps=M^2-r^2.
$$

Here $p=P_1=P_+$ is the upper endpoint and $s=P_2=P_-$ the lower; the letters denote positions before primality is tested. Sorting any pair $a+b=2M$ with $2\le a\le b$ yields the unique radius $r=M-a=b-M$. Thus $S_M$ includes the diagonal $r=0$ and the endpoint $s=2$. At $E=4$ it consists solely of $r=0$. The geometric triangles are nondegenerate for $0<r<M$; the mask uses the smaller physical domain above.

### M02 · Reflection and the coprime carrier

*Domain: All physical radii; the reduction applies off the diagonal.*

$$
\iota_E(x)=E-x,\quad \iota_E^2(x)=x,\quad \gcd(s,E)=\gcd(s,p).
$$

$$
g=\gcd(M,r)=\gcd(r,p)=\gcd(r,s).
$$

At $r>0$, two prime endpoints are distinct and coprime. Therefore retaining only $\gcd(s,E)=1$ off the diagonal retains every off-diagonal witness. This screen implies $g=1$ because a common divisor of $M,r$ divides $s,E$. The converse can fail by parity; for example $M=5,r=1$. Handle $r=0$ directly by primality of $M$. The unrestricted masks work on the full physical domain without screening.

## 2. The forward and reverse coordinate grid

### T01 · The same modulus row, two different cells

*Domain: 0 < r < M; d > 0 for a modular row.*

$$
\mathrm{qr}(N,d)=(\lfloor N/d\rfloor,N\bmod d),\qquad \mathrm{qr}(M,p)=(0,M),\quad\mathrm{qr}(E,p)=(1,s).
$$

$$
2(M\bmod p)=p+(E\bmod p),\qquad \mathrm{qr}(p,M)=(1,r),\quad \mathrm{qr}(s,M)=(0,s).
$$

A geometric point $(N,d)$ is a grid location; its cell label is $(Q,R)$ with $N=dQ+R$. Since $s<M<p<E<2p$, doubling $M$ on row $p$ takes exactly one carry and leaves $s$. On row $s$, writing $p=ks+\rho$ gives $E=(k+1)s+\rho$. The reverse operation on endpoints is the reflection $\iota_E$, so the same radius is used in both masks.

### T02 · Vertices, shears and reflection

*Domain: Euclidean plane, 0 < r < M.*

$$
A=(p,0),\ B=(s,0),\ C=(E,p),\ D=(M,p),\ H=(E,s),\ F=(M,s).
$$

$$
S_h(x,y)=(x-My/h,y),\qquad h x'=h x-My,\qquad h\in\{s,p\}.
$$

The two even-target triangles are $ABC$ and $ABH$; their midpoint partners are $ABD$ and $ABF$. Use $ABC$ versus $ABF$ for the mixed comparison. The original repeated lower vertex specifies the segment $BF$; its length is retained below. At height $h$ the shear fixes the base, takes the even-target apex to the midpoint apex and has determinant one. The fraction-free equation works at prime moduli dividing $h$. The reflection $(x,y)\mapsto(E-x,y)$ swaps $A,B$ and takes $(E,h)$ to $(0,h)$, with $(M,h)$ exactly halfway between them.

### T03 · Areas from both sides of the parabola

*Domain: 0 < r < M; polynomial identities extend to r = 0.*

$$
\mathcal A_+=rp,\quad\mathcal A_-=rs,\qquad s^2+2\mathcal A_-=W=M^2-r^2=p^2-2\mathcal A_+.
$$

$$
\mathcal A_++\mathcal A_-=2Mr,\qquad\mathcal A_+-\mathcal A_-=2r^2.
$$

$$
(r^2+p^2)-M^2=2\mathcal A_+,\qquad M^2-(r^2+s^2)=2\mathcal A_-.
$$

The base is $p-s=2r$ and each height is the endpoint value itself. Expanding $p(p-2r)$ and $s(s+2r)$ gives the common product. For the diagonal shear trace $x-y$, the lower even/midpoint apexes yield $p,r$ and the upper even/midpoint apexes yield $s,-r$; the last trace is signed integer arithmetic.

### T04 · The Cayley coordinate and the quotient sector

*Domain: 0 < r < M; rational slope formulas.*

$$
t=\tan\angle BCA=\frac{p-s}{p+s}=\frac rM,\quad w=\tan(\angle BDA/2)=\frac rp,\quad v=\tan(\angle BFA/2)=\frac rs.
$$

$$
w=\frac{t}{1+t},\quad t=\frac w{1-w},\quad v=\frac{w}{1-2w},\quad \frac{s}{p}=\frac{1-t}{1+t}=1-2w.
$$

$$
k=\lfloor p/s\rfloor,\quad \frac{k-1}{2k}\le w<\frac{k}{2(k+1)},\qquad \rho=p-ks=(k+1)r-(k-1)M.
$$

$$
\operatorname{den}(w)=p/g,\qquad \operatorname{den}(v)=s/g.
$$

At $C$, the two side vectors are $(-s,-p)$ and $(-p,-p)$; the absolute determinant divided by the positive dot product is $(p-s)/(p+s)$. The same determinant/dot ratio at $H$ yields the same even-target apex angle. The vertical symmetry lines at $D,F$ bisect the respective apex angles. Substitute $p/s=1/(1-2w)$ into $k\le p/s<k+1$ for the sector, then expand $p-ks$. Cancelling the gcd in each half-angle slope gives the reduced denominators. For $g=1$ each denominator retains the full endpoint, hence its LPF, GPF and prime exponents.

The coordinates at a glance:

| Height | Even-target apex | Midpoint apex | Triangle area |
| --- | --- | --- | --- |
| $p=M+r$ | $C=(2M,p)$ | $D=(M,p)$ | $rp$ |
| $s=M-r$ | $H=(2M,s)$ | $F=(M,s)$ | $rs$ |

## 3. Pythagoras, Ptolemy and the mixed segment

### G01 · The circle and its interior chord midpoint

*Domain: 0 < r < M.*

$$
O=(M,M),\quad OA^2=OB^2=OC^2=OH^2=M^2+r^2,\qquad OF^2=r^2.
$$

$$
\operatorname{Pow}(F)=OF^2-(M^2+r^2)=-M^2.
$$

Subtracting $O$ gives displacements $(r,-M),(-r,-M),(M,r),(M,-r)$ for $A,B,C,H$. On the line $y=s$ the circle equation gives $(x-M)^2=M^2$; its endpoints are $(0,s)$ and $H=(E,s)$. Their midpoint is $F$. Thus $F$ lies inside this circle with the same signed power at every radius for a fixed target. $D$ has the analogous property on the row $y=p$.

### G02 · Ptolemy on the four boundary points

*Domain: 0 < r < M; cyclic order B,A,H,C.*

$$
BH\cdot AC=BA\cdot HC+AH\cdot CB,\qquad p^2+s^2=(2r)^2+2ps.
$$

Both diagonals have squared length $p^2+s^2$, the two short sides $BA,HC$ have length $2r$, and $AH,CB$ have lengths $\sqrt2\,s,\sqrt2\,p$. Ptolemy then gives the displayed equality. For the mixed comparison, use the distance from the boundary point $C$ to the interior point $F$ directly.

### G03 · The mixed displacement selects the prime 5

*Domain: All integer placements; the triangle interpretation uses 0 < r < M.*

$$
C-F=(M,2r),\quad J=CF^2=M^2+4r^2=W+5r^2=5M^2-4W.
$$

$$
N_d=M^2+d^2r^2=W+(d^2+1)r^2,\quad \gcd(N_d,W)=g^2\gcd(d^2+1,W/g^2).
$$

Pythagoras measures the horizontal shift by $M$ and the vertical shift by $p-s=2r$. Subtracting $W=M^2-r^2$ produces the coefficient $5$. More generally, divide $M,r$ by $g$; the reduced radius is coprime to $W/g^2$. Euclid’s gcd identity yields the second formula for every integer $d$ (with $M\ge2$, $0\le r<M$). For primitive placements, $\gcd(J,W)=\gcd(5,W)$; at $d=1$ the primitive common factor instead divides $2$. If $25\mid W$ on a primitive placement, exactly one factor of $5$ divides $J$. The mixed segment geometrically realizes $d=2$.

## 4. Channel 5 as two Boolean predicates

### F01 · Opposite-leg residue identities

*Domain: Every physical radius, including shared-divisor placements.*

$$
D_-=BF^2=AF^2=r^2+s^2,\qquad D_+=BD^2=AD^2=r^2+p^2.
$$

$$
D_-\equiv r^2\pmod s,\quad D_-\equiv5r^2\pmod p;\qquad D_+\equiv r^2\pmod p,\quad D_+\equiv5r^2\pmod s.
$$

Use $s=p-2r$ and $p=s+2r$ before squaring. For $g=1$, it follows that $\gcd(D_-,s)=\gcd(D_+,p)=1$, while $\gcd(D_-,p)=\gcd(5,p)$ and $\gcd(D_+,s)=\gcd(5,s)$. Each $D$ denotes a squared distance, not a length to be squared again.

### F02 · Exact Boolean decoder, including the shared 5 case

*Domain: All M ≥ 2 and r in S_M. No primitivity input.*

$$
b=[5\mid J],\quad \ell_-=[5\mid D_-],\quad \ell_+=[5\mid D_+].
$$

$$
[5\mid p]=b\land\ell_-,\qquad [5\mid s]=b\land\ell_+.
$$

Because $J\equiv ps\pmod5$, $b$ holds precisely when at least one endpoint is divisible by $5$. If $5\mid p$, the upper identity in F01 gives $5\mid D_-$. Conversely, if $b$ holds and $5\nmid p$, then $5\mid s$; now $p=s+2r$ forces $5\nmid r$, so $D_-\equiv r^2\not\equiv0\pmod5$. This proves the upper equivalence. Exchange $p,s$ and the signs to prove the lower one. When both endpoints are multiples of $5$, both output bits are true. Equivalently this happens precisely when $M\equiv r\equiv0\pmod5$.

### F03 · From a divisibility bit to a proper hit and an LPF owner

*Domain: Physical endpoints n ≥ 2.*

$$
H^+_5[r]=b\land\ell_-\land[p>5],\qquad H^-_5[r]=b\land\ell_+\land[s>5].
$$

$$
O_5(n)=[5\mid n]\land[n>5]\land[2\nmid n]\land[3\nmid n].
$$

The divisibility bit includes the prime self-placement $n=5$. The size guard converts it to a proper divisor hit. Checking smaller primes then attributes the hit to owner $5$ precisely when $5$ is the least prime factor. The channel can tag any species divisible by $5$; its exponent and other contributors come from the endpoint factorization. An existing modulo-5 strike and its geometric realization mark the same radius and side. They earn one hit in the ledger.

**Modulo-5 truth table.** When $M$ is a unit modulo $5$, divide $r$ by $M$ in that field. Scaling the squared lengths by the unit $M^2$ preserves their zero bits. All entries in the first column are residues modulo $5$.

| Residue condition | $5\mid J$ | $5\mid D_-$ | $5\mid D_+$ | $5\mid p$ | $5\mid s$ |
| --- | --- | --- | --- | --- | --- |
| $M=r=0$ | 1 | 1 | 1 | 1 | 1 |
| $M=0,\ r\ne0$ | 0 | 0 | 0 | 0 | 0 |
| $r/M=0$ | 0 | 0 | 0 | 0 | 0 |
| $r/M=1$ | 1 | 0 | 1 | 0 | 1 |
| $r/M=2$ | 0 | 1 | 0 | 0 | 0 |
| $r/M=3$ | 0 | 0 | 1 | 0 | 0 |
| $r/M=4$ | 1 | 1 | 0 | 1 | 0 |

## 5. Both prime masks, their intersection and the exact ledger

### B01 · Align before combining

*Domain: Any physical window S ⊆ S_M; complement is relative to S.*

$$
U=\{r\in S:\operatorname{Prime}(p)\},\quad L=\{r\in S:\operatorname{Prime}(s)\},\quad G=U\cap L.
$$

$$
G[r]=U[r]\land L[r],\quad \#G=\sum_{r\in S}[\,\operatorname{Prime}(M+r)\,][\,\operatorname{Prime}(M-r)\,].
$$

Give both arrays the same bit index $r$. Equivalently intersect the set of upper primes in the upper window with the reflected set $\{E-s:s\text{ prime in the matching lower window}\}$ and subtract $M$ from each surviving upper coordinate. A set bit yields the endpoints $(s,p)$ immediately. On an actual-upper-prime carrier every upper bit is already true: the lower bit selects the survivors.

### B02 · Construct each mask from modular strikes

*Domain: S ⊆ S_M; q prime.*

$$
H_q^+=\{r\in S:r\equiv-M\pmod q,\ q<p\},\quad H_q^-=\{r\in S:r\equiv M\pmod q,\ q<s\}.
$$

$$
Q_M=\{q:\operatorname{Prime}(q),\ q^2\le2M-2\},\quad H^\pm=\bigcup_{q\in Q_M}H_q^\pm.
$$

$$
U=S\setminus H^+,\quad L=S\setminus H^-,\qquad G=S\setminus(H^+\cup H^-).
$$

The congruences express divisibility of the two endpoints. The size guard keeps the prime self-hit. Every composite endpoint $n$ has a prime factor $\operatorname{LPF}(n)\le\sqrt n\le\sqrt{2M-2}$: if every factor of a composite exceeded its square root, its factor pair would have product larger than $n$. Thus the finite horizon supplies complete coverage on both sides, including $q=2$ whenever needed. With a truncated prime list, the complement is the survivor mask for exactly those channels. A shorter list gives the full prime mask when its actual-LPF coverage is proved.

### B03 · Four Boolean states and counting with overlap

*Domain: Any finite physical window with complete owner coverage.*

$$
A=|H^+|,\quad B=|H^-|,\quad K=|H^+\cap H^-|,\qquad |G|+A+B=|S|+K.
$$

$$
|G|\ge1\quad\Longleftrightarrow\quad A+B<|S|+K.
$$

$$
O_q^\pm=\{r\in H_q^\pm:\operatorname{LPF}(M\pm r)=q\},\qquad |H^\pm|=\sum_{q\in Q_M}|O_q^\pm|.
$$

The identity follows by inclusion–exclusion on $H^+\cup H^-$. XOR of the hit masks selects the singly blocked radii; AND of the hit masks selects bilateral credit; AND of the prime masks selects witnesses. Each composite has a unique LPF, so the owner fibers on one side are disjoint. Raw proper-divisor fibers can overlap on the same side. Take their union first, or use LPF ownership before summing. Bilateral credit is the intersection of the two unions even when the two endpoints have different owners.

### B04 · What a class-wide result requires

*Domain: A specified midpoint class C; geometry and Boolean identities above are uniform.*

$$
\forall M\in\mathcal C,\ M\ge2\ \Longrightarrow\ \exists r\in S_M:\ r\in G_M.
$$

For a concrete target the set of all witness radii is computed exactly. For a class, a proof can supply a surviving radius for each member, or establish the strict inequality in B03 on a permitted window for every member. The channel-5 decoder identifies the exact placements removed or retained at that channel. The class-wide step concerns the union with the remaining channels on the same window; it is a separate arithmetic obligation. The universal status established here is exact decoding and exact witness-set recovery.

**Truth table after complete proper-hit coverage.**

| Upper hit | Lower hit | Upper prime | Lower prime | Witness AND | Hit XOR | Overlap credit |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 1 | 1 | 0 | 0 |
| 0 | 1 | 1 | 0 | 0 | 1 | 0 |
| 1 | 0 | 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 | 0 | 0 | 1 |

## 6. Worked placements

| $E$ | $r$ | $(p,s)$ | $J$ | $D_-$ | $D_+$ | Reading |
| --- | --- | --- | --- | --- | --- | --- |
| 36 | 7 | (25, 11) | 520 | 170 | 674 | Upper endpoint 25 = 5²; geometry selects a proper upper 5-hit. |
| 36 | 13 | (31, 5) | 1000 | 194 | 1130 | Lower endpoint 5 is prime; retain radius 13. |
| 14 | 4 | (11, 3) | 113 | 25 | 137 | Both endpoints are prime. D_minus=25 activates a leg alone; J=113 clears the gate. |
| 30 | 10 | (25, 5) | 625 | 125 | 725 | Both divisibility bits are true. Upper 25 is a proper 5-hit and lower 5 is a prime self-hit. |
| 52 | 19 | (45, 7) | 2120 | 410 | 2386 | Upper endpoint 45=3²·5: a proper 5-hit belongs to LPF owner 3. |
| 420 | 61 | (271, 149) | 58984 | 25922 | 77162 | Upper 271, lower 149. Both endpoints are prime on the 420 window. |
| 4 | 0 | (2, 2) | 4 | 4 | 4 | The diagonal 2+2: a witness with degenerate triangles. Use the direct prime bit. |

**Full masks for $E=36$.** With $M=18$ the bit indices are $0,\ldots,16$.

$$
U=\{1,5,11,13\}.
$$

$$
L=\{1,5,7,11,13,15,16\}.
$$

$$
U\cap L=\{1,5,11,13\}.
$$

The lower–upper pairs are $17+19$, $13+23$, $7+29$, $5+31$.

**Earlier $420$ example.** On $M=210,r=61$, the modular labels on row $271$ are $(0,210)$ and $(1,149)$. The two triangle areas are $61\cdot271=16\,531$ and $61\cdot149=9\,089$; hence $149^2+2(9\,089)=40\,379=271^2-2(16\,531)$. The angle coordinates are $t=61/210$ and $w=61/271$. On the off-diagonal core-screened carrier for $E=420$, $5\mid M$ and $5\nmid r$, so both endpoint-5 bits are clear. The full physical ledger below retains every radius, including screened-out positions.

**Exact ledger totals on the full physical window.**

| $E$ | Radii | Upper hit | Lower hit | Bilateral credit | Witnesses |
| --- | --- | --- | --- | --- | --- |
| 4 | 1 | 0 | 0 | 0 | 1 |
| 36 | 17 | 13 | 10 | 10 | 4 |
| 420 | 209 | 175 | 163 | 159 | 30 |

For $420$, the equality is $30+175+163=209+159$. Counts for narrower prime or coprime carriers use their own window and overlap; the table identifies its window explicitly.

## 7. Reference implementation and validation

Bit 0 is the center, bit 1 the next physical radius. Masking after integer complement confines negation to the chosen finite width. For a smaller window encoded by `Wbits`, intersect the two prime masks with `Wbits` before reading results. `triangle5` is an exact alternative way to set the channel-5 bits; the all-prime routine already includes that channel whenever the horizon calls for it.

```python
from math import isqrt

def radius_masks(M):
    """Return integer bitsets (upper prime, lower prime, witnesses); bit r labels r."""
    if M < 2:
        raise ValueError("M must be at least 2")
    width = M - 1                         # r = 0,...,M-2
    valid = (1 << width) - 1
    N = 2*M - 2                           # largest physical endpoint
    h = isqrt(N)
    sieve = [True] * (h + 1)
    sieve[0] = sieve[1] = False
    for q in range(2, isqrt(h) + 1):
        if sieve[q]:
            for j in range(q*q, h+1, q):
                sieve[j] = False
    up_hit = low_hit = 0
    for q in range(2, h + 1):
        if not sieve[q]:
            continue
        for r in range((-M) % q, width, q):
            if M + r > q:
                up_hit |= 1 << r
        for r in range(M % q, width, q):
            if M - r > q:
                low_hit |= 1 << r
    U = valid & ~up_hit
    L = valid & ~low_hit
    return U, L, U & L

def triangle5(M, r):
    """Divisibility bits then proper-hit bits, in (upper, lower) order."""
    p, s = M+r, M-r
    J, Dm, Dp = M*M + 4*r*r, r*r + s*s, r*r + p*p
    b = J % 5 == 0
    u, l = b and Dm % 5 == 0, b and Dp % 5 == 0
    return (u,l), (u and p>5, l and s>5)
```

**Exact checks.** I ran the implementation printed above for $2\le M\le500$ ($4\le E\le1000$): all 499 pairs of prime masks and their intersections agreed bit-for-bit with direct trial division. All 124,750 physical placements $0\le r\le M-2$ agreed with direct divisibility for both geometric channel-5 bits and both guarded strike bits. All 25 residue pairs modulo $5$ were also checked separately.

A separate arithmetic sweep used the 124,750 positive-radius placements $1\le r<M$ in the same midpoint range, including 76,115 primitive placements and 4,950 with both endpoints divisible by $5$. It checked the quotient cells, paired square identity, Cayley sector and reduced denominators, Ptolemy identity, signed power, channel decoder and the gcd scaling for $d=0,\ldots,8$. The physical and geometric sweeps have equal sizes but different boundary radii. The identities for unrestricted $M,r,d$ follow from the derivations, independently of either finite sweep.

## 8. Kernel crosswalk and next proof obligation

The following are named declarations in the reviewed ES_Zeros sources. The mixed-apex decoder and Boolean bridge above are developed here as mathematics and reference code.

| Source snapshot | Relevant declarations | Role |
| --- | --- | --- |
| [Step51 · source](https://drive.google.com/file/d/10Oe1MxNcDRIVkt1T_E8u5cnsX8CCnbSq/view?usp=drivesdk) | `even_anchor_and_midpoint_triangle_correspondence`; `upper_endpoint_quotient_one_and_remainder_eq_lower`; `midpoint_doubling_quotient_carry` | Lower-height geometry, signed shear and the upper quotient-one row. |
| [Step57D · source](https://drive.google.com/file/d/1Oo7_3woZFhqZl1JSUxKv5RtZ_zRJqRuo/view?usp=drivesdk) | `restricted_135_triangle_fourfold_lock` | Cayley, lower-prime screened carrier and species restrictions on that carrier. |
| [Step121 · source](https://drive.google.com/file/d/14p5JLm0cntjAQnNtTxn-UR0_ojy2im-T/view?usp=drivesdk) | `qrCell_eq_zero_self_of_lt`; `prime_self_birth_and_properStrike_qrCell_iff` | Quotient-zero row, prime self-cell and proper strikes. |
| [Step126 · source](https://drive.google.com/file/d/1r3zBcZCFQqM_PaW5619_ceYRPiYAIeZS/view?usp=drivesdk) | `triangle_general_qk_shear_sector_lock`; `triangle_parabola_shear_decomposition` | Lower-endpoint quotient sectors and product decomposition. |
| [Step160 · reciprocal bitset](https://drive.google.com/file/d/121q7Z_60w9mnS_WFf857KCkxFpjsnGz-/view?usp=drivesdk) | `omc_xor_and_bilateral_decomposition`; `omc_set_symmDiff_union_inter` | Boolean and set operations for single and bilateral hits. |
| [Step160 · proper LPF](https://drive.google.com/file/d/1-1G9gwrLe4hCRoQRLK1UdfW5Ygrm9v64/view?usp=drivesdk) | `properLPF_iff_composite_and_square_onset`; `properLPF_union_card_eq_sum`; `properLPF_survivors_eq_goldbach_radii`; `bilateral_properLPF_exact_ledger`; `goldbach_of_properLPF_caps_and_overlap` | The survivor set, exact ownership ledger and strict-margin receiver. The survivor interpretation takes physical bounds and actual-owner coverage; the full finite horizon supplies both on the physical domain. |

1. Reuse the Step51/121 grid cells and Step126 sectors. Express the added shear and Cayley equalities with integer or rational arithmetic.
2. Derive J, D_minus and D_plus by coordinate expansion; prove both iff statements in F02 over ZMod 5 or by elementary divisibility, including the shared-prime case.
3. On the physical Finset, prove equality of each guarded triangle-5 set with the corresponding proper-divisor set; intersect with minFac = 5 to obtain the proper LPF fiber.
4. Use finite horizon coverage from minFac squared ≤ endpoint. Reuse Step160's survivor-set equality and bilateral ledger. Promote a class result when a class-wide margin or constructive selection is supplied.

**Deliverable boundary.** For each target the Boolean computation returns the exact set of witness placements. For a proposed midpoint class $\mathcal C$, the remaining class-specific result is a proof that this set contains a physical radius for every $M\in\mathcal C$. The exact owner/credit inequality in B03 and a direct construction of such a radius are two ways to supply it.

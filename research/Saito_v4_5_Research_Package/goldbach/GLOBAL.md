# Global PA–PA counts, repeated-face bound, and positive density in fixed-ratio midpoint blocks

## Physical carrier and exact receipts

For E=2M take the upper primes p in (M,E−3] and their reflected odd x=E−p in [3,M). W_all counts every prime x, including 3. W_unit imposes gcd(x,6)=1. Hence W_all=W_unit+[E−3 prime] for M>3. The diagonal p=M is outside the target. With B=M−1, z=floor(B^(1/4)), delete only proper head strikes t|x, t≤z, t²≤x on the unit rail. On remaining addresses let h count distinct tail primes t>z with t|x, t²≤x. Put M_i=Σ binom(h,i), and Q=# items x=r²t with r≠t primes above z. Every composite is rank at most three after head clearance. Small prime seeds survive, the proper square onset retains exactly the right semiprime strike, and all three factors of a surviving triprime are proper because the product of any other two exceeds √B. This gives the pointwise identity

    3 W_unit = 3 M₀ − 3 M₁ + 2 M₂ + Q.

For semiprime / square / cube one proper owner contributes no net credit; a repeated noncube triprime has two proper owners and the one Q correction, and a distinct triprime has three proper owners. Read the separate first-owner ledger for a disjoint partition over all composite x. First-ownership is independent of species. The program constructs the least proper prime by descending proper strike writes, and checks the sum of full owner buckets plus W_all equals the size of the upper prime rail. Primality is checked directly for both physical endpoints. A second enumeration over ordered prime triples checks distinct and repeated cubic counts class by class.

| M | Upper primes | Unit x | M₀ | M₁ | M₂ | Q | W_unit | W_all |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 342 | 55 | 55 | 55 | 29 | 4 | 4 | 30 | 30 |
| 3,319 | 388 | 193 | 124 | 57 | 1 | 1 | 68 | 68 |
| 3,320 | 389 | 195 | 160 | 74 | 6 | 3 | 91 | 92 |
| 3,321 | 389 | 389 | 241 | 104 | 6 | 3 | 142 | 142 |
| 2,097,153 | 140,336 | 140,336 | 55,380 | 30,762 | 5,029 | 229 | 28,047 | 28,047 |
| 2,097,154 | 140,336 | 70,135 | 29,452 | 17,087 | 3,285 | 138 | 14,601 | 14,601 |
| 37,781,386 | 2,118,924 | 1,059,396 | 374,174 | 225,861 | 48,312 | 813 | 180,792 | 180,792 |

The three mod-6 possibilities are E=0 (every upper prime >3 clears 3 on reflection), E=2 (p=1 mod 3 clears), and E=4 (p=2 mod 3 clears). The ordered (p mod 12,x mod 12) labels and the chiral sign χ₄(p)χ₄(x) are retained for every unit witness. At 3,320 the additional pair is (3,6637). At 342 the global owner union has 25 elements against 55 upper primes. At E=75,562,772 these counts are 1,938,132 and 2,118,924. The Run 36 W2 peak statistic concerns three different sampled blocks and a different hit count. [Run 36 producer](https://drive.google.com/file/d/1rhDCuDkBdM9PnOXUiz75RaUGblA7hEzk/view) · [Run 36 receipt](https://drive.google.com/file/d/1FOnnqTu-_HB2fRmqEVHgay9UYt2cjps4/view)

## Vanishing repeated-triprime error

Every member of Q corresponds injectively to distinct primes (r,t), r repeated, with r>z, t>z and r²t≤B. Thus

    Q ≤ Σ_{z<r≤√(B/(z+1)), r prime} π(B/r²)
      ≪ (B/log z) Σ_{r>z, r prime} 1/r²
      ≪ B/(z log²z).

For the first bound use the elementary Chebyshev π(y)≪y/log y and B/r²≥z+1. For the second, partial summation of the same estimate or dyadic doubling gives Σ_{r>z} r^(−2)≪1/(z log z). Restoring restrictions on the reflected prime and its chiral mark only reduces this count. The full upper-prime denominator is ≫M/log M by the established zero-PNT prefix bound θ(2M−3)−θ(M)≥(1−3e−o(1))M. Therefore

    Q / |P_up| = O(M^(−1/4)/log M).

This is an absolute correction bound on the full rail. At a given M the first two strike moments may still absorb all candidates.

## Why c₆ and stepping leave a correlation to control

On the unit reflected rail c₆(x)=(1−2[2|x])(1−3[3|x]) equals 1. The factor cofactors of a unit x also clear 6. On all upper primes the signed sum of c₆(x) is 3·#unit−2·#upper. The largest tested shell gives −1,059,660 while W_all=180,792. A weighted fourth-root identity on the surviving unit rail therefore reproduces W_unit exactly, with no independent sign saving. The period-six intersquare factorial receiver has a different carrier.

Holding an upper prime fixed in E→E+2 makes the comparable lower endpoints x,x+2 coprime. Counting releases, new blockages, and exterior prime entries/exits gives an exact frame difference. From M=342 to 343, 18 common upper primes have both endpoints composite. At p=359 the lower endpoints 325 and 327 have LPFs 5 and 3. The full W drops from 30 to 16. The three consecutive frames 3319..3321 have W=68,92,142 while the old single owner 73 had no donors. Distinct obstruction owners can still occupy the same transported upper address. This is the precise gap in using one-owner zero-persistence to infer a global strict reserve.

## Zero-PNT transfer to many actual Goldbach midpoints

Use the new fixed factorial-bank norm e=6573568213/31250000000000. The v3 density-two argument yields (1−e−o(1))u≤θ(u)≤(1+e+o(1))u. The passage from ψ to θ costs o(u) by elementary prime-power bounds. Uniformity on u between X and a fixed multiple of X follows directly from this asymptotic statement. Let λ=1.0005, h=λ−1, and R=2h−2(1+λ)e>0.

For each lower prime 3<x≤X take **all** upper primes p in (2X−x,2λX−x]. Every pair has p>x and midpoint M=(x+p)/2 in (X,λX]. For each x the log mass of these upper primes is at least (R+2e x/X−o(1))X, uniformly. The physical ordering means each pair is counted once. Let V_M count these pairs at a given M. The sum of their double log weights is at least

    (R(1−e) + e(1−3e) − o(1)) X².

Indeed Σ_{p≤X}p log p = Xθ(X)−∫₁ˣθ(t)dt ≥ ((1−3e)/2−o(1))X². The seeds ≤3 cost o(X²). Dividing by log X·log(2λX) yields

    liminf [ (log X)²/X · mean_{X<M≤λX} V_M ]
       ≥ [R(1−e)+e(1−3e)]/h > 0.73712.

Here λ is a ratio in the midpoint coordinate, distinct from a square-shell ratio. The first moment is a statement about actual prime endpoints across the entire moving window. To turn this into a positive proportion of midpoints requires an upper second moment; the unrestricted one-prime cap alone would be insufficient.

**Elementary second-moment bound.** Write A(M)=∏_{p|M,p>2}(p−1)/(p−2). For fixed M in this block, sieve potential x up to X by the ν(p) residue classes 0 and 2M modulo p. There is one forbidden class when p|2M, two otherwise. Extend ν multiplicatively to squarefree numbers, and put f(d)=ν(d)/d, g(p)=f(p)/(1−f(p)), with g multiplicative on squarefree support. Let z=⌊X^(1/6)/log X⌋. Count both endpoints larger than z by a Selberg upper square restricted to squarefree d≤z; the discarded x≤z add at most z. Its main term is X/G with G=Σ_{d≤z, d squarefree}g(d). For completeness write y_r=Σ_{r|d}l_d f(d) for sieve weights l₁=1. The main quadratic form Σ l_d l_s f([d,s]) is Σ y_r²/g(r) by the divisor identity 1/f(t)=Σ_{r|t}1/g(r). The choice y_r=μ(r)g(r)/G gives 1/G and, by inversion, |l_d|≤g(d)/f(d)≤d. The interval remainder is O(Σ_{d,s≤z}ds ν([d,s]))=O(z⁶)=o(X/log²X), uniformly in M. Physical zero classes contribute nonnegative squares, which is exactly the direction needed for this upper estimate.

Set t=z^(1/3). Under Euler-product weights g(d) on squarefree divisors of the primorial through t, the mean of log d is Σ_{p≤t}ν(p)log(p)/p≤2log t+O(1) by the elementary first Mertens estimate. At least (1/3−o(1)) of that weight has d≤z, by Markov. Its total is ∏_{p≤t}(1−ν(p)/p)^−1 ≥ (log t)²/(2A(M)): compare odd factors to (1−1/p)^−2, use the factor 1/2 at 2, and use the harmonic sum as a lower bound for the elementary Euler product. Thus

    V_M ≤ (1944+o(1)) A(M) X/log²X ≤ 2000 A(M) X/log²X

eventually, uniformly in the block. The floor remainder and the small-x count are absorbed using A(M)≥1. Also the block mean of A² tends to C=∏_{p>2}(1+((p−1)²/(p−2)²−1)/p)<10. Expand A² as Σ_{d|M}f₁(d) with nonnegative squarefree coefficients. The mean through X tends to Σ f₁(d)/d by dominated convergence; subtraction of the two endpoints gives the same limit in a fixed-ratio block. For the bound on the product use log(1+s)≤s and the upper 3/[p(p−2)] on its local increment. Summing over all integers ≥3 gives at most 9/4, and exp(9/4)<10.

Split the first moment at V_M ≥ (7/10) M/log²M. On the lower set V_M is bounded by (7/10)λX/log²X. Cauchy–Schwarz on the upper set and the second moment bound give a limiting inferior for its fraction of at least

    (0.73712 − 0.7 λ)² / (10·2000²) > 3·10^(−11).

In particular more than 10^(−11) of all midpoints in every sufficiently large such block have W_unit≥V_M≥0.7M/log²M, have M composite, and have 2M−3 composite. The last two restrictions discard o(X) indices by Chebyshev. They therefore preserve the limiting lower density, and also give the same eventual conservative bound relative to residual midpoints in that block. The small explicit fraction reflects the elementary sieve constants; it is not a numerical density estimate. No effective onset is supplied. On these residual M the full disjoint owner-union inequality has an actual margin ≥0.7M/log²M. Uniform positivity at every residual M remains open.

**Reproducibility.** Run python3 -B run.py. The seven global counts, independent cubic correction, mod-12 rows, actual LPF buckets, frame differences, new block constants, and three finite Selberg quadratic-form checks are regenerated. Asymptotic proofs use the displayed estimates and the fixed bank; finite tests by themselves do not certify them.

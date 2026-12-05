# The new lemniscate spine and its signed root branches

The source for this calculation is the newer #085 axis lemniscate and its quarter-turn, not the older 19UP procession registry. Run 36 actually tests an algebraically irrational coordinate on this curve at v=1/3. Its geometric root enclosure and its separate rational factor-chart example are grounded in distinct coordinates. [Run 36 W1 source, section on the axis lemniscate](https://drive.google.com/file/d/1nNxvN424RnUYMPPjMq923Awo-M-DEQ3U/view) · [Spine unification theorem](https://drive.google.com/file/d/1c8nRr9RRJ7yHR-C7MsDHxpccQMkITD90/view) · [Quarter-turn source](https://drive.google.com/file/d/13xZNHh-WhBUAnSyZvLtrtvBRoRqoDxOq/view)

On (u²+v²)²=λ(u²−v²), with λ>0 rational and signed v rational, set t=u². The two branches have

    t± = (λ−2v² ± √[λ(λ−8v²)])/2.

Real branches require λ≥8v². Within them u is rational precisely when the inner discriminant is a square in ℚ and the chosen t is also a square in ℚ. At a positive real root the sign of u chooses a reflected half of that branch. The other sign is sign(v). As v passes through zero, the axes must be treated separately. At λ=2, v=1/3 the two values t are 8/9 ± √5/3. The outer value reproduces Run 36. A more discriminating test uses v=2/5. There the same positive-positive quadrant, on the same horizontal line, has u=6/5 on the outer branch and u=√6/5 on the inner branch. Flipping either sign leaves the rationality test intact. Thus the quadrant and the position within its branch have distinct roles. At v=1/2 the two branches meet, and at v=3/5 the horizontal slice has no real point.

## Physical Goldbach addresses

The native 45-degree rotation and negative-conjugate inversion start from an ordered factor pair (p,x). Put P=px, E=p+x, D=p²+x². For the native orientation, the signed coordinates scaled by √2 are

    U=−2P(p+x)/D,      V=2P(x−p)/D,     V/U=(p−x)/(p+x).

They satisfy (U²+V²)²=4P(U²−V²). If p>x>0, this convention selects the negative-negative quadrant. Swapping the factors flips V. Taking antipodes supplies the remaining two quadrants. Retaining V/U removes the √2 introduced by the coordinate convention. When E=2M and r=(p−x)/2,

    (V/U)²=1−P/M²,      P=M²−r².

For a proposed integer product P, 0<P<M², an integral pair with sum 2M exists exactly when M²−P is a perfect integer square. Rationality of the slope is equivalent to this square test since a rational square root of an integer is an integer. Keep the physical clips x≥3 and the parity r opposite to M to force odd coordinates. Each candidate r gives one P; strict monotonicity on r>0 gives injectivity. The upper coordinate then exceeds M. Two prime endpoints are equivalent to Ω(P)=2 because both coordinates exceed one. The upper/lower order excludes the diagonal square at r=0. This yields a species-resolved physical interpretation

    W_PA,all(2M) = #{1≤r≤M−3 : r and M have opposite parity, Ω(M²−r²)=2}.

The program directly factors the MUR products on every eligible radius on four small frames. It recovers 30, 68, 92 and 142 pairs, independently of the upper-prime sweep. Every valid r already passes the real/integer root test. The additional two-factor condition is precisely the arithmetic information a universal lower bound must supply.

On the lower cubic face x=abc the derivative of (t−a)(t−b)(t−c) has rational roots exactly when (a+b+c)²−3(ab+bc+ca) is square. If two roots coincide and the third differs, this radicand is (a−c)² after ordering the repeated root first. At E=75,562,772 the independent cubic sweep found 15,712 distinct-prime triprimes with irrational derivative roots and 121 with rational ones. All 813 repeated, noncube triprimes have rational derivative roots. The square test therefore removes many distinct-factor rows from consideration as a repeated-factor correction. For exact identification retain the cubic discriminant zero and exclude cubes. These are roots of the derivative, not a change in the prime factors themselves. [Exact Species/Cardano source](https://drive.google.com/file/d/1MEI118iC5Z0CnKg1pyiQPeoLK7naiL-8/view)

These are elementary branch and address derivations from the named source equations. The mission includes no new Lean declarations.

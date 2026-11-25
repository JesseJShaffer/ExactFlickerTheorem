# J1 distinct-owner handoff bound

November 24, 2026. ExactFlickerTheorem research checkpoint. This is a paper derivation with an independent arithmetic replay. Lean integration of the new bound is pending.

## Clipped release bound

Fix the receiving target \(E+12\), a legal common donor clip, and a common upper endpoint ceiling \(B<(z+1)^3\). Choose a bank of known lower primes \(a\) on legal mod-12 lanes. Select donors whose old mirror \(E-a\) is composite with least prime factor \(p\le z\). Require the receiving mirror \(E+12-a\) to clear every prime divisor through \(z\). Partition the selected donors into disjoint groups by physical tile, residue \(r\), and old owner \(p\). Each group \(G\) has supply \(N_G=|G|\).

Write \(a=12j+r\). If a selected donor stays blocked, its new owner is a prime \(q>z\) with \(q^2\le E+12-a\). Its frame solves
\[
12j \equiv E-r \pmod p,\qquad
12j \equiv E+12-r \pmod q.
\]
The old square-onset guard is \(p^2\le E-a\). The two phases give one class modulo \(pq\) for \(j\) and one class modulo \(12pq\) for \(a\). For a class \(\rho\bmod pq\) clipped to \([L,U]\), set \(j_0=L+((\rho-L)\bmod pq)\). Its capacity is zero when \(j_0>U\), and otherwise \(1+\lfloor(U-j_0)/(pq)\rfloor\).

For each late \(q\), count the possible addresses in the frame interval from the first to the last donor of \(G\), subject to both square guards. The replay computes the old head owner on the ambient rail and keeps only positions with old owner \(p\). It forms a second, tighter cap by also requiring the prospective cofactor \((E+12-a)/q\) to clear the head. Since \(q>z\), this cofactor condition is equivalent to the receiving mirror clearing the head. At these \(q\)-hits the square guard ensures head divisibility and proper head occupancy coincide. Let \(U_G\) be the sum of these cofactor-conditioned capacities over \(z<q\le\lfloor\sqrt B\rfloor\).

Each receiving composite has such a \(q\). The cubic ceiling gives at most two prime factors counted with multiplicity after the head screen. Its smaller prime factor is the only late source satisfying the square-onset guard. Consequently every persistent obstruction in \(G\) occurs in the capacity sum. Every old mirror in \(G\) is composite, so the remaining donors are releases. Thus
\[
W(E+12)\ \ge\ \sum_G \max(0,N_G-U_G).
\]
The same inequality holds for any subcollection of the disjoint groups. The replay reports it again using only groups with at least two donors.

This is a lower-bound producer for the rescued-owner term of PS10. The kernel supplies lpfOwnerSlice, stepReleased, the guarded wave clocks, and the rail cofactor prefix. A Lean adapter can use the injection from each persistent donor into its clipped \(p,q\) hull address, followed by disjoint summation. Retained witnesses can contribute a separate disjoint floor.

- [Native owner partition and step conservation](https://drive.google.com/file/d/1G0wLMA4i7YY1J4sd71OyHObOmRii6RJC/view)
- [PS10 two-channel continuance](https://drive.google.com/file/d/1geUFomrBhsL6epX4RlwZATmbua1aR7n7/view)
- [Rail cofactor prefix](https://drive.google.com/file/d/1DQLYSew_RvqyFsMSeHZP59j3ZkwaaRfj/view)
- [A.7 carrier](https://drive.google.com/file/d/13PWYftozgSM0iKs3wF-a5RN6-eufZYfm/view)

## Factorial obstruction on a fixed bank

Let \(H=N!\) and \(t\) be a legal offset in a bounded reset. A strictly interior Extremis donor has \(a>2\Delta\) and \(2\le t\le\Delta\). Put \(d=a-t>1\). Its mirror is \(H-d\). For the primorial \(P=\prod_{\ell\le N,\ \ell\ {\rm prime}}\ell\),
\[
\gcd(H-d,P)=\gcd(d,P).
\]
If \(d\le N\), then \(d\mid H\), so \(H-d\) is composite once \(H>2d\). Moreover \(\operatorname{lpf}(H-d)=\operatorname{lpf}(d)\). The predecessor \(H-d-12\) obeys the same rule at distance \(d+12\). On a legal unit rail those two least prime factors exceed 3 and differ, since any common prime divisor would divide 12.

For any fixed finite bank in the clip, once \(N\) exceeds its largest distance plus 12, every admitted donor is blocked at every offset of the fixed reset. For sufficiently large \(N\), the chosen fixed bank and both mirrored endpoints lie inside the strict Extremis windows. Survival requires \(a-t>N\) and, more precisely, \(a-t\) must be \(N\)-rough. If \(q\) is the first prime above \(N\) and \(a-t<q^2\), a head-clear distance \(a-t>1\) is itself prime. In that range head clearance already requires primes at both \(a\) and \(a-t\).

## Replay

The cases use \(H=N!\), Extremis width \((N-1)!/4\), receiver head cutoff \(z=\lfloor H^{1/3}\rfloor\), and tiles of 256 frames. The default lower donor clip is \([1441,12000]\). The \(5040\)-step reset uses \([10081,30000]\). All displayed intervals contain even targets only. The clip includes the predecessor mirrors for the first six targets. The bound uses releases and needs no pre-existing witness at the predecessor.

| \(N\) | Reset width | Inclusive targets | Cases | Minimum cofactor-conditioned floor | Minimum floor using only groups with at least two donors |
|---:|---:|---|---:|---:|---:|
| 13 | 720 | 6,227,020,802–6,227,021,520 | 360 | 29 | 7 |
| 14 | 720 | 87,178,291,202–87,178,291,920 | 360 | 19 | 6 |
| 15 | 720 | 1,307,674,368,002–1,307,674,368,720 | 360 | 21 | 6 |
| 16 | 720 | 20,922,789,888,002–20,922,789,888,720 | 360 | 22 | 3 |
| 13 | 5,040 | 6,227,020,802–6,227,025,840 | 2,520 | 53 | 10 |

All 3,960 case checks are positive, spanning 3,600 distinct even targets. The source clocks and the head conditions supply the bound. Independent trial division checks a lower prime, a new prime mirror, and its old composite mirror on every positive case. A separate brute-force check independently matched the exact release counts on 6,960 donor/target positions at \(9!\).

Replay with Python 3 and its standard library.

```sh
python3 audit_handoffs.py 13 --verify --output replay_13.json
python3 audit_handoffs.py 14 --verify --output replay_14.json
python3 audit_handoffs.py 15 --verify --output replay_15.json
python3 audit_handoffs.py 16 --verify --output replay_16.json
python3 audit_handoffs.py 13 --delta 5040 --donor-top 30000 --verify --output replay_13_delta5040.json
```

## Remaining J1 statement

For the actual growing A.7 carrier, prove at each prescribed lag that the sum of the certified release floor and any disjoint retained-witness floor is at least one. A sufficient form is to construct a legal group with \(N_G>U_G\) at that lag. This requires a uniform supply bound for lower primes paired with head-clear translated distances and a compatible capacity bound for the late cofactors on their physical hull. The factorial obstruction proves that a scale-independent short donor clip gives zero supply eventually. The replay certificates apply to the displayed resets.

[Current J1 renewal statement](https://docs.google.com/document/d/1PSX7k28aVNopRPrVL-P3W41CrWflNsFT/edit)

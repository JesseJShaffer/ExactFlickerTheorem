# Full-lag capacity on one strict A.7 reset

## Physical carrier and prospective debit

Let \(H\) be the old bitmap limit, \(\Delta\) the even reset width, and \(V=W_{\rm ext}\) the fractional sliver width. For every legal even target \(H+2\le E\le H+\Delta\), choose the fixed lower subclip

\[
2\Delta<a<V-\Delta,\qquad a\text{ odd}.
\]

Then \(b=E-a\) lies in \([H-V+\Delta,H-\Delta)\). The upper bound follows from \(E\le H+\Delta\) and \(a>2\Delta\). The lower bound follows from \(E\ge H+2\) and \(a<V-\Delta\). This subclip is inside both strict repeating-middle clips and uses only the old bitmap. The exact lower boundary restriction reserves \(a\in[\Delta,2\Delta]\) as unused donor capacity for this particular certificate. At each target the lower and reflected residues determine the legal mod-12 orientation. The positive physical coordinates map to the A.7 forward slots through \(s=(E-H-2)/2\) and \(j=(H-1-b)/2\).

On any fixed odd lower-prime bank \(F\) with \(3\le b\le B\), choose a cutoff \(z\) with \(B<(z+1)^3\). Let \(R_z(E)\) be the number of donors whose mirrors avoid the full early-owner screen. Put \(L_z(b)=\sum_{q>z}[q^2\le b][q\mid b]\) using all prime sources through \(\lfloor\sqrt B\rfloor\). Let \(W\) be a wheel whose primes are at most \(z\). Every term \(q\) of \(L_z(b)\) is coprime to \(W\), so \(\gcd(b,W)=1\) is equivalent to \(\gcd(b/q,W)=1\). This yields an exact product-ray realization of the prospective cofactor debit and its signed margin

\[
U_W(E)=\sum_{a\in F}L_z(E-a)[\gcd(E-a,W)=1],
\qquad
M_W(E)=R_z(E)-U_W(E)\le W(E).
\]

Here \(W(E)\) is the witness cardinality on the same bank. Each composite on the early-screened subcarrier has one late LPF and a prime cofactor, including the square case. Its contribution survives every cofactor wheel through \(z\). The prospective debit also includes ghost pairs, as detailed in the [cofactor update](Dual_Gear_And_Cofactor_Clock.md). On a disjoint spatial partition, take the maximum of zero and the forest and cofactor floors on each sector. Both floors apply to the sector's own witness population. Sum only across disjoint sectors.

## Ordered gear packets on the same target

Take the translated lower sites with offsets \(A(0,2,11,167)\), which come from the \(F_3,F_3^2,F_7,F_7^2\) packet. Choose \(A=420\) so the four lower sites stay on one mod-12 rail. If the sites are all prime and in \(F\), at every target their reflections form the signed packet with scale \(-A\) and the corresponding translated anchor. All four reflected sites stay in the upper clip by the fixed lower subclip.

Every triple has difference gcd equal to \(A\) or \(3A\). No prime outside the anchor can hit three packet sites at the same target. The pairwise differences, before scaling, are \(2,11,167,9,165,156\). Thus only \(11,13,167\) can hit two sites among primes outside 420. After the 2,310 screen only 13 and 167 can do so. Any complete obstruction of the surviving four sites must spend at least two distinct owners, and it must spend at least three if only one owner is eligible for a double. These restrictions are unconditional and hold at every lag on the clipped packet. Their use in a strict uniform upper bound still requires a bound on which distinct sources are available together.

The finite replay partitions 724 of the 8,717 native lower donors into 181 disjoint gear packets selected by increasing first coordinate. The remaining donors are grouped in physical tiles of width 2,310 with exact lower rails. The numerical portfolio gain from this partition comes from sector clipping. The gear owner ceiling above is available as an additional arithmetic restriction for a future prospective sector debit.

## A pointwise floor from two exact lag moments

Fix a single even family and its own ordered lag clip of \(N\ge1\) targets. For the integer signed cofactor margin \(m_s=M_W(E_s)\), let \(S=\sum_s m_s\) and \(Q=\sum_s m_s^2\). Centering the sequence and applying Cauchy to the other \(N-1\) entries gives the unconditional floor

\[
m_s\ \ge\
\left\lceil
\frac{S-\left\lfloor\sqrt{(N-1)(NQ-S^2)}\right\rfloor}{N}
\right\rceil
\qquad\text{for every }s .
\]

For \(N=1\) the formula gives \(S\). For larger \(N\), write \(v_s=Nm_s-S\), so \(\sum_s v_s=0\) and \(\sum_s v_s^2=N(NQ-S^2)\). Then \(v_s^2\le(N-1)\sum_{t\ne s}v_t^2\). Rearranging gives the displayed inequality. The integer square root uses the fact that \(v_s\) is integral.

The two sums can be produced by intersections of physical source rays. On a family chart \(E_s=E_0+hs\), each divisibility event for a donor \(a\) solves \(hs\equiv a-E_0\bmod q\) on the original lag interval with the onset \(E_s-a\ge q^2\). The implementation records the reduced period, clips the quotient to the admissible lag interval, and rejects empty rays. Early avoidance expands by subtracting the intersection with each new early ray. Wheel avoidance uses the same operation on the late-source events. For a signed finite ray representation \(m_s=\sum_i c_i[\,s\in A_i\,]\), the exact two moments are

\[
S=\sum_i c_i|A_i|,\qquad Q=\sum_{i,j}c_i c_j|A_i\cap A_j|.
\]

Intersections preserve the physical guard interval and its clipped quotient. The dedicated ray replay forms these two sums directly and compares them against the independently tabulated finite margins. Its full early-owner and late-owner sums retain the native square-cutoff horizon. An efficient growing-scale certificate would need a compressed count or certified bound on the first and second sums. The [first-pivot grouped conductor ledger](../../Goldbach/Research/PairedContinuation/FirstPivotMobiusEngineArchiveImport.lean) is an existing candidate for that compression.

## Finite results

The A.7 test takes \(H=10!=3{,}628{,}800\), \(A(E)=9!\), \(V=A(E)/4=90{,}720\), and \(\Delta=5!=120\). All 60 targets from \(3{,}628{,}802\) through \(3{,}628{,}920\) are included. The early cutoff is 153 and the source horizon is 1,904. The signed moment floor uses the cofactor wheel 510,510.

| Family | Pointwise tile and gear-packet floor | Clipped-ray moment floor |
|---|---:|---:|
| E00 | 906 | 543 |
| E02 | 470 | 284 |
| E04 | 469 | 262 |
| E06 | 892 | 545 |
| E08 | 441 | 227 |
| E10 | 451 | 185 |

The tile-only portfolio has minimum 432. The packet partition raises the minimum to 441 at E08 target \(3{,}628{,}916\). The independent witness audit has minimum 743 over the cycle. The direct source-ray calculation produces a positive floor in each family.

The three weakest archived mod-2310 branches by mod-6 coupling were replayed on their original absorbed banks. Each has 157 lags and two mod-12 families.

| Target phase mod 2,310 | Families | Archived forest floor | Matched tile portfolio floor |
|---:|---|---:|---:|
| 942 | E00 and E06 | 2,584 | 11,460 |
| 734 | E02 and E08 | 1,233 | 5,706 |
| 268 | E04 and E10 | 1,183 | 5,610 |

These are complete finite lag tests for one native reset and three archived branches. The growing-frame condition still needs a uniform lower bound on the first signed moment and upper bound on its spread, or a stronger sector bound that uses the gear-source capacity and controls distinct-owner handoffs.

[Capacity replay](replay_full_lag_capacity.py) · [Capacity results](full_lag_capacity_replay.json) · [Clipped-ray replay](replay_clipped_lag_moments.py) · [Clipped-ray results](clipped_lag_moments_replay.json)

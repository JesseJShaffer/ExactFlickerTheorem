# Grouped return periods for the strict A.7 lag moments

Start from the [signed cofactor margin and guarded lag rays](Full_Lag_Capacity.md). A ray that fills its whole residue class on the given lag interval contributes to its complete phase table. All remaining rays keep their physical support and signed weight. A single-hit ray stays attached to its physical lag. This gives \(m(s)=P(s)+B(s)\), with \(P(s)=\sum_d P_d(s)\) periodic in the relevant return periods and \(B(s)\) the remaining clipped-ray contribution.

## Complete returns and exact clipped remainder

Let \(\alpha_d(r)\) be the signed weight of phase \(r\) in \(P_d\), \(g=\gcd(d,e)\), and \(L=\operatorname{lcm}(d,e)\). Write

\[
M_{d,g}(c)=\sum_{r\equiv c\ ({\rm mod}\ g)}\alpha_d(r),
\qquad T_d=\sum_r \alpha_d(r).
\]

On any complete joint return of length \(L\), each compatible phase pair occurs once in its exact quotient interval. The product sum is therefore

\[
\sum_{s\ {\rm in\ one\ joint\ return}}P_d(s)P_e(s)
  =\sum_{c\bmod g}M_{d,g}(c)M_{e,g}(c).
\]

Centering at the periodic means \(T_d/d,T_e/e\) subtracts \(T_dT_e/g\). The centered complete return contribution is zero for coprime periods, and also when one table is uniform on the shared \(g\)-phases. This is the finite signed-ray counterpart of the existing [depth-band Gram orthogonality](../../Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean).

For a clipped interval of \(N\) lags, count \(\lfloor N/L\rfloor\) complete returns. The remaining \(N\bmod L\) positions are counted by intersecting the exact clipped quotient rays. When \(L>N\) the entire contribution lies in this remainder. The final spread still uses the actual sums on the finite interval, including the clipping corrections to the means.

## Signed projection of clipped rays

The mixed term can be computed without crossing every periodic ray with every clipped ray. Define the signed phase sum

\[
B_d(r)=\sum_{\substack{s\ {\rm in\ the\ lag\ clip}\\s\equiv r\ ({\rm mod}\ d)}}B(s).
\]

Then \(\sum_s P_d(s)B(s)=\sum_r\alpha_d(r)B_d(r)\). On one clipped ray \(s=a+jt\) of length \(b\), its \(d\)-phase image has period \(d/\gcd(d,t)\) in \(j\). Each full turn contributes once to each compatible phase. The remaining quotient range gives the exact final partial turn. This groups the mixed term by the actual signed phase masses and preserves the native clip. Single-hit rays contribute directly to their phase buckets.

For a finite marginal \(f\), write \(D(f)=N\sum f^2-(\sum f)^2\). The mixed contribution to \(D(m)\) is twice

\[
D(P,B)=N\sum_sP(s)B(s)-\Bigl(\sum_sP(s)\Bigr)\Bigl(\sum_sB(s)\Bigr).
\]

Replacing this signed term by the upper bound \(+\sqrt{D(P)D(B)}\) is arithmetically valid. It loses the negative transport observed in the strict A.7 trials, so the replay records the resulting weaker certificate as a control.

## Source-phase children

For a family with targets \(E_s=E_0+12s\), partition the existing legal lags into \(s=r+pt\), keeping the original physical targets and the quotient interval of each nonempty child. A ray of native period \(d\) has reduced period \(d/\gcd(d,p)\) in the child, when that phase is compatible. Recompute the signed moments in each child and take the minimum of the child floors. Each family certificate then covers every original lag. The tested \(p\in\{5,7,11\}\) divide neither the physical family stride nor each other. Each child has at least three lags in the wider reset.

## Replay scope

The established 120-wide reset is replayed on its original strict subclip. The 720-wide trial uses the same \(H=10!\), \(A(E)=9!\), and \(W_{\rm ext}=90{,}720\) with the exact common lower subclip \([1{,}441,89{,}999]\). The upper reflection stays inside both repeating-middle bounds. This gives 60 targets per family on the complete wider reset, the same early cutoff 153, and the complete source horizon 1,904. Cofactor wheel 510,510 is used throughout. The replay reads native sources and never reads upper-arm prime outcomes.

| Family | Whole-family floor | Five contiguous cells | Five mod-5 phase cells | Energy between mod-5 cells |
|---|---:|---:|---:|---:|
| E00 | −166 | 364 | 577 | 57.52% |
| E02 | −136 | 188 | 275 | 54.93% |
| E04 | −169 | 148 | 275 | 60.79% |
| E06 | −220 | 412 | 487 | 55.86% |
| E08 | −161 | 109 | 256 | 59.00% |
| E10 | −113 | 166 | 302 | 66.45% |

Both partitions have twelve physical targets per child. Each table entry is a lower floor for every target in that family. The weakest mod-5 floor is 256 on E08, compared with 109 for the equal-size contiguous partition. The mod-7 and mod-11 partitions also certify this reset, with overall floors 178 and 175 respectively.

For this comparison let the centered energy of the whole family be \(Q-S^2/N\). Subtracting the sum of \(Q_c-S_c^2/N_c\) across its children leaves the energy between child means. For the contiguous cells this accounts for 0.27–4.39% of the energy across the six families. The mod-5 classes separate much more of the variation in the signed margin. These shares measure the effect of conditioning on the lag phase. They combine all source and clipping terms appearing in that phase.

On the 720-wide E08 clip, \(D(P)=891{,}459{,}636\), \(D(B)=637{,}816{,}931\), and \(D(P,B)=-751{,}158{,}846\). The exact total spread is \(26{,}958{,}875\). The unsigned-cross upper bound yields nonpositive child certificates in this replay. Signed projection is necessary for this tested variant. The 120-wide replay reproduces the earlier exact moments and floors in all six families.

## Growing-frame condition

On each physical phase child with \(N_c>1\) and \(S_c>0\), the two-moment certificate is positive when \(S_c^2>(N_c-1)D(m_c)\). In periodic and clipped components the mixed contribution must satisfy

\[
2D(P_c,B_c)<\frac{S_c^2}{N_c-1}-D(P_c)-D(B_c).
\]

This identifies the signed term to control in a uniform argument. For distinct large prime return periods whose product exceeds the child length, the pair contributes only through its clipped remainder. A bound made only of complete-period orthogonality would leave those pairs uncovered. A growing-frame proof still needs uniform bounds for the signed projection and mean on the actual reset family.

[Grouped replay](replay_grouped_lag_gram.py) · [Saved moments and phase floors](grouped_lag_gram_replay.json)

# 5UP–MUR–Space — R020C Coupled Wave / Prime–Semiprime Strict-Margin Research Handoff

**Date:** 2026-10-23 (America/Phoenix)  
**Canonical parent:** R019C SHA256 `bc7ce5a32692cf4f69a3d91249f78d63daa789aae440279615640598eb472cda` (575 theorem objects, 119 sources).  
**Task:** R020 independent lower-prime source and upper-semiprime capacity bounds, and a phase-coupled alternative.  
**Evidence:** elementary universal arithmetic identities, classical prime number theorem/Mertens asymptotics, independently checked finite arithmetic, and separately stated open uniform analytic estimate.  
**Custody:** R018B → R019C → R020C; historical R019/R020 Oct17 are separate; source kernels unchanged.

## 1. Fixed native-compatible physical populations

For **even E=2M≥6**, define `z=max(2,floor_cuberoot(E))`; then `z<M` and `E−3<(z+1)^3`. Let

```
x odd, 3 ≤ x ≤ M; y=E−x ∈ [M,E−3], odd.
ProperClear_z(n) ⇔ ∀ prime ℓ≤z, (ℓ∣n ⇒ n=ℓ).
```

Every proper-z-cleared endpoint is prime or semiprime of Ω-depth two, with semiprime factors >z. The full proper physical base splits into disjoint PP, PS, SP, SS. As in R019C,

```
S(E)=|PP|+|PS|       [prime-lower source rows]
U(E)=|PS|+|SS|       [upper semiprime rows, lower proper screen]
S(E)−U(E)=|PP|−|SS| [exact signed exchange].
```

The BC15 native source obstructions are the PS component after a guarded typed transport; the upper U includes the SS component. The lower self-prime, square and mixed cofactor subtypes remain distinct. Goldbach E=4 is handled separately as 2+2.

## 2. Prime-self guarded CRT split: an exact universal identity

Let W=∏_{3≤ℓ≤z, ℓ prime}ℓ, and W*=∏_{3≤ℓ≤z, ℓ∤E}ℓ. Set

```
P(E,z) = #{prime x : z<x≤M}
T(E,z) = #{p·q : p,q prime, z<p≤q, M≤p·q≤E−3}
```

Count every semiprime once using its unique ordered prime factors p≤q; prime squares p=q appear exactly once. The maximum lower factor is floor(sqrt(E−3)). The **unfiltered upper rough-semiprime population T** depends only on factorization, range and parity. Each upper semiprime has odd factors, so `x=E−pq` is odd and lies on the physical carrier.

Define the two coprime-core populations

```
S0(E,z)=#{prime x : z<x≤M, gcd(E−x,W)=1},
U0(E,z)=#{p·q as in T : gcd(E−p·q,W)=1}.
```

Define the prime-self populations

```
s(E,z)=#{prime x : 3≤x≤z, gcd(E−x,W)=1},
u(E,z)=#{p·q as in T : x=E−p·q prime and 3≤x≤z}.
```

**Exact statements:**

1. `S=S0+s`, `U=U0+u`, `0≤s,u≤π(z)−1`.
2. For prime x>z and semiprime pq with p,q>z, the full-W coprime screen is equivalent to the W*-screen: every resonant prime ℓ∣E is automatically admissible on units.
3. The core is governed by the common unit-residue indicator `f_E(a)=1[gcd(E−a,W)=1]` on the multiplicative unit group `(ℤ/Wℤ)^×`.
4. The allowed proportion is exactly

\[
\boxed{\alpha(E,z)=\frac{1}{\varphi(W)}\sum_{a\in(\mathbf Z/W\mathbf Z)^\times}f_E(a)
=\prod_{\substack{3\le\ell\le z\text{ prime}\\\ell\nmid E}}\frac{\ell-2}{\ell-1}.}
\]

The resonant odd primes dividing E contribute factor 1. An explicit local factor at nonresonant ℓ is `(ℓ−2)/(ℓ−1)`. These are exact complete-period CRT populations; actual clipped prime placements appear in the subsequent discrepancy.

## 3. Exact source-lower/cofactor-upper provider decomposition

Define two signed, exact arithmetic discrepancies

\[
d_S(E)=S_0(E,z)-\alpha(E,z)P(E,z),\quad
 d_U(E)=U_0(E,z)-\alpha(E,z)T(E,z).
\]

These functions are built from prime progression and semiprime cofactor counts, with no Goldbach-pair/witness membership predicate in their construction. Define the **coupled Wave/Shear phase discrepancy**

\[
\boxed{\varepsilon(E)=d_S(E)-d_U(E).}
\]

The exact integer/rational balance is

\[
\boxed{S(E)-U(E)=\alpha(E,z)[P(E,z)-T(E,z)]
+\varepsilon(E)+s(E,z)-u(E,z).}\tag{R020-EXCHANGE}
\]

Consequent independent source and capacity functions can be chosen from any certified inequalities `d_S≥−A_S`, `d_U≤A_U`:

```
S_low = max(0, floor(alpha*P − A_S))
U_high = ceil(alpha*T + A_U) + (π(z)−1)
```

provided the floors/ceilings and certified error bounds are interpreted exactly. A sharper shared-phase provider requires only one one-sided bound `epsilon≥−B(E)` and yields the direct sufficient condition

\[
\boxed{\alpha(E,z)[P(E,z)-T(E,z)]> B(E)+\pi(z)-1.}\tag{R020-STRICT}
\]

Here B(E) is any independently proved upper bound on `−epsilon(E)` (including a nonnegative magnitude bound). This is the **R020C quantitative proof interface**; its universal numerical input is OPEN.

## 4. Exact Dirichlet-character / Wave-phase cancellation

Characters are on the finite abelian group `(ℤ/Wℤ)^×`. For every character χ, define

\[
\hat f_E(\chi)=\frac1{\varphi(W)}\sum_{a\in(\mathbf Z/W\mathbf Z)^\times}f_E(a)\overline{\chi(a)}.
\]

The local coefficients factor as a CRT tensor:

| Odd prime ℓ≤z | Local χ | Exact local Fourier coefficient |
|---|---|---|
| ℓ divides E | principal | 1 |
| ℓ divides E | nonprincipal | 0 |
| ℓ does not divide E | principal | (ℓ−2)/(ℓ−1) |
| ℓ does not divide E | nonprincipal | −conj(χ(E))/(ℓ−1) |

This follows from the orthogonality sum over unit residues and the single deleted residue `a=E (mod ℓ)`. Resonant local nonprincipal sectors vanish **exactly**; the effective character conductor therefore factors through W*.

For any χ, write the prime and GPF/LPF semiprime source sums

\[
A_\chi=\sum_{\substack{z<q\le M\\q\text{ prime}}}\chi(q),
\qquad
B_\chi=\sum_{\substack{z<p\le\sqrt{E-3}\\p\text{ prime}}}\chi(p)
\sum_{\substack{\max(p,\lceil M/p\rceil)\le q\le\lfloor(E-3)/p\rfloor\\q\text{ prime}}}\chi(q).
\]

By Fourier inversion and multiplicativity `χ(pq)=χ(p)χ(q)`, the new **universal exact spectral cancellation identity** is

\[
\boxed{\varepsilon(E)=\sum_{\chi\ne\chi_0}
\hat f_E(\chi)\,[A_\chi-B_\chi].}\tag{R020-SPECTRAL}
\]

This is one coupled source-minus-cofactor prime-wave sum with a shared MUR phase. It retains actual quotient/remainder and interval clipping via the p-dependent q limits. It also removes all nonprincipal character sectors at resonant primes dividing E.

By orthogonality/Parseval, because f_E∈{0,1},

\[
\boxed{\sum_{\chi\ne\chi_0}|\hat f_E(\chi)|^2=\alpha(1-\alpha).}
\]

Thus a rigorous mean-square sufficient control is

\[
|\varepsilon(E)|\le\sqrt{\alpha(1-\alpha)}
\sqrt{\sum_{\chi\ne\chi_0}|A_\chi-B_\chi|^2}.
\]

The criterion is exact when α=1 as well: all nonprincipal coefficients vanish and epsilon=0. The mean-square sum is a proposed independent analytic provider; the numerical host must preserve the actual conductor, clipping, parity and self-prime corrections.

## 5. New universal positive leading-gap theorem (using PNT and Mertens)

Define T precisely as above. As even E→∞ with z=max(2,floor(E^(1/3))), the **classical prime number theorem and partial summation** give

\[
P(E,z)=(1+o(1))\frac{M}{\log E},\qquad
T(E,z)=(\log2+o(1))\frac{M}{\log E}.
\]

**Proof sketch with explicit asymptotic mechanism:** write the least semiprime factor as `p=E^t`, `1/3<t<1/2`. For any fixed δ>0 on `p≤E^(1/2−δ)`, `p²<M` for all sufficiently large E, so the q interval is `[ceil(M/p),floor((E−3)/p)]`. Uniformly in this fixed t-range, PNT gives a prime-q count `(1+o(1))(M/p)/((1−t)log E)`. The prime-p harmonic Stieltjes measure is `dt/t`. The leading integral is

\[
\int_{1/3}^{1/2}\frac{dt}{t(1-t)}
=\left[\log\frac{t}{1-t}\right]_{1/3}^{1/2}
=\log2.
\]

The upper frontier `p>E^(1/2−δ)` is bounded by PNT/prime upper estimates with total contribution `O(δ M/log E)` as E→∞; then let δ↓0. The fixed endpoint shifts and prime-square frontier produce lower-order terms. This proves

\[
\boxed{P(E,z)-T(E,z)=(1-\log2+o(1))\frac{M}{\log E}>0}
\]

for every sufficiently large even E. No midpoint residue assumptions occur in P or T.

For odd primes, let `C₂=∏_{p>2}(1−1/(p−1)²)` (classical convergent twin-prime local product). The exact finite factorization is

\[
\alpha(E,z)=\left[\prod_{3\le p\le z}\frac{p-2}{p-1}\right]
\prod_{\substack{3\le p\le z\\p\mid E}}\frac{p-1}{p-2},
\]

hence `α(E,z)` is at least the first bracket. Mertens' product theorem yields

\[
\prod_{3\le p\le z}\frac{p-2}{p-1}
=\frac{2 C_2 e^{-\gamma}+o(1)}{\log z}.
\]

Combining `log z∼(log E)/3` with the semiprime ratio supplies the unconditional *uniform-in-even-E main-term lower envelope*

\[
\boxed{\alpha(E,z)[P(E,z)-T(E,z)]\ \ge
\left(6 C_2 e^{-\gamma}(1-\log2)+o(1)\right)
\frac{M}{(\log E)^2}.}\tag{R020-MAIN-FLOOR}
\]

The coefficient `6 C₂ exp(−γ)(1−log2)` is approximately **0.6824**. Prime-self edge counts satisfy `π(z)=o(M/(log E)^2)`.

**All-large-E sufficient analytic target:** a uniform one-sided bound

\[
\boxed{\varepsilon(E)\ge -c\frac{M}{(\log E)^2}}
\]

for every sufficiently large even E, with a fixed `c<6 C₂ exp(−γ)(1−log2)`, together with the exact core/self split, implies `S>U` eventually. A stronger `epsilon=o(M/(log E)^2)` uniformly is also sufficient. This is a concrete *non-enumerative*, *non-Goldbach-witness-input* target stated in source/cofactor character sums.

**Scope note:** PNT/Mertens establish the leading term. The spectral discrepancy estimate and the host Lean transport are the two separately tracked proof tasks.

## 6. Independent bounded audit and hostile policies

`r020_exact_ap_exchange.py` builds prime truth and smallest-prime-factor tables independently of R019C's semiprime generator. It checks the exact proper source, rough T, core U, prime-self edges, rational α and exact signed equation. With `--verify-primary`, it cross-checks all new S,U values against the separately implemented R019C semiprime generator. It uses under 8 GiB and completed the supplied 1.2-million upper-bound set in ~13 seconds in this container.

**626 target configurations PASS:** every even 6..1200 and 28 selected additional targets through 1,200,000; exact identity on all; all exact source-capacity margins positive; positive leading main on all. The conservative sufficient bound `main−|d_S|−|d_U|−(π(z)−1)` was positive for **622/626**; the four zero-bound cases E=28,32,34,58 retain exact positive margins. This is a finite comparison of certified analytic-structure components.

**Unscreened cap test:** On **203/626** targets the raw rough-semiprime T population was larger than the prime source S. Explicitly screening the complementary lower endpoint matters; this is a countercase to using T directly as a universally adequate cofactor upper cap.

| E | z | α | P | T | α(P−T) | d_S−d_U | s−u | Exact S−U |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 500 | 7 | 0.416667 | 49 | 16 | 13.75 | −1.75 | 0 | 12 |
| 10,000 | 21 | 0.304362 | 661 | 300 | 109.875 | 0.125 | 0 | 110 |
| 100,000 | 46 | 0.250596 | 5,119 | 2,665 | 614.963 | 25.037 | 2 | 642 |
| 1,000,000 | 100 | 0.212200 | 41,513 | 23,528 | 3,816.422 | −26.422 | 4 | 3,794 |
| 1,200,000 | 106 | 0.416037 | 49,071 | 27,397 | 9,017.193 | 165.807 | 5 | 9,188 |

`r020_character_ledger.py` independently checks 340 local Fourier coefficients, 192 unit residues of four W=105 test cases, and four complete source-minus-semiprime character sums. The maximum floating complex reconstruction error was <2×10⁻¹⁵. Universal character identities have the orthogonality proof in §4.

## 7. Native FiberSpace proof contracts, in priority order

1. **R020C-01** `proper_core_self_split`: under physical bounds and cubic z, prove `S=S0+s`, `U=U0+u`, including x=p self and prime squares q=q; transport actual BC15 source and obstruction carriers via explicit injective radius coordinate maps.
2. **R020C-02** `resonant_phase_quotient`: on primes x>z and semiprimes u=pq with both factors>z, the proper core screen modulo W factors through W*; encode distinct prime modulus, quotient/residue, and mirrored MUR phase.
3. **R020C-03** `source_cofactor_signed_exchange`: exact cardinal/rational identity in §3 and existing R019C PP/PS/SP/SS cancellation; native BC16 raw/Qstar/K/J guards remain explicit.
4. **R020C-04** `local_character_factor` and `spectral_prime_semiprime_exchange`: local character orthogonality, CRT tensor, prime p*q multiplicativity, signed source/cofactor weighted cancellation, character L² identity.
5. **R020C-05** `rough_semiprime_log_two_asymptotic`: analytic source PNT and controlled p frontier; use explicit imported Mathlib classical results where available or retain a verified standalone mathematical lemma prior to formal import.
6. **R020C-06** `uniform_coupled_phase_error_provider`: independent one-sided bound on epsilon at scale M/log² E (or direct explicit finite E-dependent quantitative bound) with one of the accepted generator/first-owner/Wave formulations. This is the **remaining global analytic obligation**.
7. **R020C-07** apply the bound to the exact strict source/capacity comparison and accepted BC15/BC16 theorem, then separately certify the finite complement and E=4.

Host status: R019C staged Lean, BC16 v4 compilation queued at latest read. R020C source is mathematical handoff; no new Lean build/axiom-query receipt in this batch. Preserve `FiberSpace-Oct23_Q` and existing Drive originals.

## 8. R020C checkpoint

**Universally derived:** proper-core/edge decomposition, exact α, resonant quotient, common local Fourier coefficients, signed coupled Fourier identity, Parseval and elementary strict conditional implication; unconditional positive leading gap through PNT and Mertens for all sufficiently large E.

**Boundedly verified:** 626 independently evaluated target certificates through E=1,200,000; Fourier check 340 local +192 global, four character-sum balances; tested source/capacity values fully cross-checked against R019C.

**Next:** provide the uniform *one-sided, phase-coupled prime-character bilinear error bound*. Strong Goldbach then follows by the strict criterion and finite base under the existing native witness equivalence; this analytic estimate remains tracked as an explicit theorem objective.

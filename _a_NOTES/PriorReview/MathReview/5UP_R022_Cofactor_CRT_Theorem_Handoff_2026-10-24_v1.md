# R022 — Independent upper rough-semiprime cofactor CRT capacity and high-collision credit

**Parent:** R021 canonical registry SHA-256 `e912d78e31cab0f404fc6e428a3e095ae3a69e09585d842a3476b866d566ef61`.
**Evidence classes:** universal elementary arithmetic; bounded independently rechecked exact calculations; native Lean adapter STAGED/UNCOMPILED; all-even strict margin OPEN.
**Custody:** append-only registry, no modifications to prior registry objects or source checkout.

## 1. Native-aligned arithmetic definitions

Even `E=2M≥6`, `z=max(2, floor(E^(1/3)))` and active prime screen `R={odd ℓ prime:ℓ≤z, ℓ∤E}`. R021 lower-source pool is `A={a prime: z<a≤M}`. Upper ordered rough-semiprime pool is `B={b=p*q: p,q primes,z<p≤q,M≤pq≤E−3}`. One representation per semiprime, ordered by its smallest prime factor. Set `m(b)=#{ℓ∈R:ℓ|(E−b)}`.

R021's fifth/fourth order signed lower certificate, **with exact small-prime self edges**, is `C2(E)=Σ_{a∈A} b5(m(a))−Σ_{b∈B} b4(m(b))+s−u`. Its exact error decomposition is

`S−U = C2 + LA + LB`, where

`LA=Σ_{a∈A,m(a)≥6} choose(m(a)−1,5)`,
`LB=Σ_{b∈B,m(b)≥5} choose(m(b)−1,4)`.

The signed source/cofactor exchange satisfies `S−U=|PP|−|SS|≤|PP|`. Thus any independently certified positive lower bound on `S−U` is sufficient for the target Goldbach prime pair.

## 2. Cofactor CRT inversion and parity

For each five-element `D⊆R` put `d=∏_{ℓ∈D}ℓ`; `d` is odd, squarefree and coprime to `p` and `q`, since `p,q>z`. The condition that five selected screen primes divide `x=E−pq` is exactly `d | E−pq`, equivalent to

`q ≡ E*p^{-1} (mod d)`.

Because `q` is an odd prime and `d` is odd, its residue class modulo `d` has a *unique odd lift* modulo `2d`. The genuine smaller-factor semiprime interval is

`Q_lo(p)=max(p,ceil(M/p))` and `Q_hi(p)=floor((E−3)/p)`, with `z<p≤floor(sqrt(E−3))`, `p` prime.

Writing `q0` for the unique odd representative in `[0,2d)`, put

`q_first=q0+2d*ceil((Q_lo−q0)/(2d))`.

The exact number of candidate odd integer slots is `0` if `q_first>Q_hi`, otherwise `1+floor((Q_hi−q_first)/(2d))`. This counts **possible** cofactor positions, with no primality assumption on `q`.

If `d>M`, every upper `b≥M` has complement `x=E−b≤M`, so the fivefold moment for this modulus is empty. For each `(p,d)`, if `2d>Q_hi−Q_lo`, there is at most one odd candidate q slot.

## 3. Quantitative upper envelope

Define `H5raw(E)` as the sum of the exact odd-q slot counts over `D⊆R` with `|D|=5,d≤M` and prime `z<p≤floor(sqrt(E−3))`. Every genuine upper ordered rough semiprime in the fifth moment occupies the corresponding slot, and prime q is the larger factor. Consequently

`B5(E)=Σ_{b∈B}choose(m(b),5) ≤ H5raw(E)`.

For any finite set `R0` of odd primes ≤z, delete candidate slots with `r|q` for any `r∈R0`, obtaining `H5wheel(E,R0)`. Because `q>z` is itself prime, it cannot be divisible by `r≤z`, so

`B5(E)≤H5wheel(E,R0)≤H5raw(E)`.

Finally, `choose(m−1,4)=(5/m)*choose(m,5)≤choose(m,5)` for `m≥5`, yielding

`0≤LB≤B5≤H5wheel≤H5raw`.

This inequality is **universal**, with no prime-in-AP distribution hypothesis. It is a coarse upper envelope if many composite candidates survive the wheel.

## 4. Independent lower credit and two-sided margin interval

For explicit smaller-prime cutoff `K≥z`, define the partial high-collision credit

`LB_K=Σ_{b=pq∈B: p≤K, m(b)≥5} choose(m(b)−1,4)`.

Its calculation uses only the prime factors `p,q` of upper semiprimes `b`, the modular complement `E−b`, and screen divisibility. **It never tests whether the lower complement `E−b` is prime**. By nonnegative summands, `0≤LB_K≤LB` and `LB_K` increases with K.

The sharpened independent lower certificate is `C22(E,K)=C2(E)+LB_K`; universally,

`C2(E) ≤ C22(E,K) ≤ S−U ≤ |PP(E)|`.

If `C22(E,K)>0`, a Goldbach prime pair exists for that target.

On the source side, `LA≤A6`, where `A6=Σ_{a∈A}choose(m(a),6)`. Ignoring primality, count odd `a` in `z<a≤M` with `a≡E (mod d)` for each 6-fold active product `d≤E−z−1`, obtaining `H6raw≥A6`. Thus also universally,

`C22(E,K) ≤ S−U ≤ C2(E)+H6raw(E)+H5wheel(E,R0)`.

The upper bound is for **source/capacity exchange**, which may be negative on hypothetical targets; it is not automatically a Goldbach-count upper bound of equal strength.

## 5. Finite verification

Main arithmetic generator `r022_cofactor_crt.py`: 113 targets through `E=1,200,000`, verifies complete R021 error identity and both independent CRT envelopes. For the tested targets all 113 C2 and C22 margins were positive; four strictly improved via selected smaller-factor cofactor credit. The separate independent `r022_independent.py` uses SPF factorization and direct odd-q divisibility rather than the modular inverse routine, confirming 15 targets and all seven linked audit quantities.

`E=1,000,000`: z=100; R021 C2=3728; actual signed exchange=3794; LA=0, LB=66. Fivefold products with d≤M: 255. The odd-q CRT-slot upper is 109; screening q by 3,5,7 reduces the upper to 101. With p≤150 the independent partial credit is 13, giving `C22=3741`. At K=110/125/150/200, the recovered credits are 6/8/13/25; at full K≥sqrt(E−3) they sum to 66. Full cofactor counting at this terminal cutoff is an **audit**, not a global proof premise.

`E=250,000`: base C2=1305, partial credit 2 at K=87, C22=1307, exact signed exchange 1309.
`E=500,000`: base C2=2288, partial credit 4 at K=114, C22=2292, exact signed exchange 2305.
`E=1,200,000`: base C2=9186, partial credit 1 at K=160, C22=9187, exact signed exchange 9188.

## 6. Lean handoff and global analytic closure

The standalone `5UP_R022_Cofactor_CRT_Adapter_Draft.lean` defines these carriers using arithmetic and stages simple conditional inequalities. Its functions are not a fresh native Track BC15/BC16 compiled proof. Native `TailClear`/first-tail-owner membership, prime-self endpoints, physical parity and midpoint boundaries require typed transport through the existing source-routed FiberSpace modules.

**Main R023 analytic obligation:** Prove independently that either `C22(E,K(E))>0` for every sufficiently large even E or a comparably strong signed source/capacity inequality. In the CRT language, this requires effective control of prime and rough-semiprime progression sums, especially the coupled high-conductor Wave phase; the raw H5 slot upper alone is not a demonstrated o(main) bound. An explicit finite threshold and independently certified base must accompany any claimed all-even closure.

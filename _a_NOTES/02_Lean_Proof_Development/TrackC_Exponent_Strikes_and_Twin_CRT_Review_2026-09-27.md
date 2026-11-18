# Track C: prime exponents, distinct strikes, and the twin CRT countercase

## Definitions that settle the exponent question

Write `v_p(x)` for the exponent of prime `p` in `x`. A **modular strike by p** is the proposition `p ∣ x`, equivalently `v_p(x) ≥ 1`. Its multiplicity `v_p(x)` does not produce additional *distinct-prime* strikes. For example, `27=3³` has one distinct prime strike and three prime factors counted with multiplicity. At `36=2²·3²`, two distinct primes strike, each with exponent two. This separates the quantity used by `T₁` and `T₂` from the exponent vector of the modular signature.

For the nth prime `Pₙ`, the unrestricted semiprimes whose **largest prime factor** is `Pₙ` are `Pₙ pᵢ` for `1≤i≤n`; the last is `Pₙ²`, giving exactly **n**. For products with exactly `k` prime factors **counted with multiplicity**, the corresponding unrestricted stage has

```text
binomial(n+k−2, k−1)
```

products: reserve one `Pₙ` and select a multiset of `k−1` factors from the first n primes. For `k=3`, this is `n(n+1)/2`, including `Pₙ³` as one of the products. For `k=4`, it is `n(n+1)(n+2)/6`. These are stage inventories before physical range, prime-source, base safety, and tail filters.

In an LPF first-obstruction sieve, `p²` is the first composite whose **least** prime factor is `p`; `p³,p⁴,…` retain that same owner. The greatest-prime-factor stage is a different ownership coordinate. A prime power has one *distinct* prime factor regardless of exponent. A composite such as `p²q` has two distinct strikes, although three factors with multiplicity.

## Effect on the current Track C kernel target

For `E=2M`, `A=baseSafeSources M N`, and `F=freshTailBlocked M N`, assume `E<(N+1)³`. If `p∈F`, the composite complement `x=E−p` has no factor `≤N`; otherwise its small prime divisor would strike the base-safe source. Thus three prime factors of x counted with multiplicity are impossible: their product would be at least `(N+1)³>E>x`. Therefore `x=q*r` with `N<q≤r`. The **only repeated-factor case in F is `q²`**. It contributes one to `T₁`, zero to `T₂`, and one to `F.card`. The distinct case `q<r≤√E` contributes two to `T₁` and one to `T₂`; if `r>√E`, it contributes one to `T₁` and zero to `T₂`. This retains the kernel identity `F.card=T₁−T₂`.

The user’s exponent question is relevant outside `F`: prime cubes and higher powers can appear among reflected complements of prime sources that were already removed by the base sieve. Counting prime factors with multiplicity as distinct tail hits would falsely inflate `T₁` and `T₂`. The revised audit records both measures separately and logs repeated factors even for base-excluded sources.

## Twin-prime countercase: what CRT establishes

For a **fixed finite** set of sieving primes through `P≥3`, the candidate centers `m` modulo `W=P#` satisfying `gcd(m−1,W)=gcd(m+1,W)=1` number

```text
∏_{5≤q≤P, q prime} (q−2).
```

Modulo 2 there is one allowed center residue; modulo 3 there is one; for each `q≥5`, two residues are forbidden and `q−2` allowed. CRT multiplies these counts. The same finite pattern repeats over W. This is a rigorous positive count of **sieve survivors** at each fixed stage, with multiplicity of a prime irrelevant to whether either endpoint is struck.

It does **not** show infinitely many actual twin primes: primes beyond P may divide the surviving endpoints. For example, `119` and `121` both survive the sieve by `2,3,5`, yet `119=7·17` and `121=11²`. A hypothetical last twin pair need not yield a single fixed repeating modular condition; the infinite collection of later prime strikes has no fixed primorial period. Hence the pasted dialogue’s claim that CRT alone forbids the twin-prime countercase is not established. The exact missing target is to find arbitrarily large centers m for which **both** `m−1` and `m+1` survive every prime divisor up to their respective square roots, rather than only primes through a fixed P.

## Revised audit and reproducibility

`trackc_prime_exponent_strike_audit_v3_2026-09-27.py` preserves the V2 largest-factor semiprime owner check and adds `exponent_events.csv`. For each repeated prime factor in the complement of a prime source, it logs the exponent, its base/tail class, the number of distinct active hits, and active multiplicity. `midpoints.csv` aggregates repeated-factor sources, base-excluded and base-safe repetitions, pure prime powers of exponent at least three, and extra active multiplicity. `owners.csv` includes the unrestricted `Ω=3,4` stage formulas. These counts do not change the Lean kernel.

```bash
python3 trackc_prime_exponent_strike_audit_v3_2026-09-27.py --self-test
python3 trackc_prime_exponent_strike_audit_v3_2026-09-27.py \
  --start 3 --stop 10000 --max-seconds 570 \
  --output-dir trackc_owner_runs --run-id exponent-strikes-3-10000-v3
```

Local self-tests passed, including `E=32`, where source `p=5` has complement `27=3³` and one distinct active strike, while source `p=7` has complement `25=5²` and one fresh tail strike. The finite run `M=3..1000` completed 998 midpoints with zero semiprime owner mismatches. At `M=1000`, 35 prime-source complements have a repeated factor; 33 were already base-excluded, while the two base-safe repeated complements are precisely the two fresh tail squares. This audit is finite evidence for the bookkeeping. The proposed owner classification and the independent strict capacity bound still require Lean proofs.

### User's completed V2 owner run

The supplied `full-owner-3-10000-v2` manifest identifies the V2 script by SHA-256 `7573c5fbf942deba3b152b76223fa081d4b85f6a46ccb935e6d80f95430b0422`, matching the saved local V2 source. Its summary reports `COMPLETE`, 9,998 midpoints, zero mismatches, and 18.976 seconds. I checked all 9,998 uploaded midpoint rows for matching independent owner/factor counts and the identities `F=T₁−T₂` and `A=F+GoldbachPairs`; there were no failures. I also summed the 581,496 owner-stage rows by midpoint: their prime, square, and double-hit slots agree with the midpoint totals, with no inventory violations. At `M=10000`: `N=27`, `A=357`, `F=126`, `T₁=136`, `T₂=10`, squares `=2`, and prime pairs `=231`. This is the completed **V2** run; the new exponent columns are in **V3**, which still needs the user's full local run.

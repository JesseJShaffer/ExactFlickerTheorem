# Track C: quotient-one signature and horizontal primorial phases

## Build checkpoint

The submitted v8 `gpf_window-build.log` reports a rewrite error at line 37:
Lean did not unfold `freshTailGPFOwner` in the left side of the inequality.
Its subsequent `sorryAx` prints are a consequence of that failed proof.
`TrackC_GPFSquareWindow_V2_2026-09-27.lean` unfolds the definition before
rewriting. It awaits a local Lean build. The earlier GPF and coset modules
compiled without this error.

## Three signature entries, with distinct jobs

For an unequal pair `E=a+b`, `b<a`, the **full signature of E** at modulus
`a` has quotient one and residual `b`: `E/a=1`, `E%a=b`. The **prime-modulus
signature of a** has its quotient-one zero at its own modulus `a`; likewise
the prime-modulus signature of `b` has a quotient-one zero at `b`.

Recording merely the number of zero prime-modulus entries loses the
quotient: `9` has one such zero, at modulus `3`, but there `Q=3`. The exact
criterion is `exists prime d, x%d=0 and x/d=1`, which is equivalent to
`Nat.Prime x`. The v9 Lean module expresses the target's `Q=1,R=b` entry
together with this criterion for both `a` and `b`.

There is no missing primality test in the interval from `sqrt(b)` to
`b/2`: every composite `b` has a prime divisor at most `sqrt(b)`. The
upper-half `Q=1` target entry is a pair readout, not a divisor search.
The GPF `r` of a semiprime loss can lie above the square-root cutoff;
its LPF `q` supplies the divisor strike, and the canonical semiprime
theorem records both factors.

## Horizontal intersection

Let `B` be the base prime cutoff and `W_B=product_{prime q≤B} q`.
For each physical prime source `p`, define

`a=p%W_B`, `t=p/W_B`, so `p=a+t*W_B`.

For a tail owner prime `r>B`, the relevant horizontal condition is

`(a+t*W_B)%r = E%r`.

The v9 module rewrites it exactly as

`(a%r+(W_B%r)*(t%r))%r=E%r`,

while retaining the `baseSafeSources` prime-source filter. This is the
intersection that bounds one GPF fiber by the count of actual physical
sources on its target phase. If `r` is outside the base primorial,
`W_B%r` is not zero; its tail phase changes across consecutive base-wheel
blocks. The combined base-plus-tail pattern has period `W_B*r` when
`r>B` is prime. A full-period count still needs a local placement bound
over the physical source interval.

The reverse pattern about `W_B` preserves coprimality to every prime in
the base wheel: `gcd(W_B,W_B-d)=gcd(W_B,d)` for `0≤d≤W_B`. It does not
preserve primality, and primes dividing `W_B` are not wheel survivors.
Factorial `B!` is a valid but generally longer common period for these
same base prime moduli.

## Targeted sweep, if needed

Count only the actual `baseSafeSources M B` in each `r` phase and log
`|C_r|`, `|freshTailGPFFiber_r|`, their overlap, and the physical window
sum. Comparing these finite integers at selected midpoints can reject an
overly strong universal capacity inequality. A sweep over a complete
primorial period cannot substitute for the local count or its Lean bound.

## Build

```bash
bash run_trackc_horizontal_signature_v9_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The new square-window fix and horizontal-signature module are drafts
until the local Lean run reports status zero and no `sorryAx`.

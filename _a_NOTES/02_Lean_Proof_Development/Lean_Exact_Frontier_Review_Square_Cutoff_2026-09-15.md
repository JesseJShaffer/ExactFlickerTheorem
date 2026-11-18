# 5UP Lean Recommendations — Exact Frontier Review / Square-Cutoff Pivot

**Checkpoint date:** 2026-09-15  
**Status:** 34-target exact frontier passed; universal inequality still open.

## Finite result

The exact tail-cutoff frontier audit returned:

```text
Targets audited:                 34
Identity failures:               0
Crossings at/before sqrt(M):     34
Crossings after sqrt(M):         0
Largest observed p*/sqrt(M):     0.853765578277 at M=166, p*=11
```

The large-scale frontier values are substantially below the earlier coarse
`3/4*sqrt(2M)` grid point, confirming that the earlier `3/4` pattern was a
sampling artifact.

## What this does establish

The owner-stage bookkeeping is internally consistent on the tested targets,
and the scale `sqrt(M)` is now a natural theorem-discovery boundary.

The exact stage target remains:

```text
H_p <= E_p
Margin_after = Margin_before + (E_p-H_p).
```

## What this does NOT establish

The script factors all relevant endpoint values.  Therefore the observed
crossing cannot be imported as an existence premise.

Moreover, the compiled sliding-coverage branch still begins on the full
`goldbachOffsetSpace` with capacity `M-1`, while the research script starts on
the parity-valid lattice.  The `p=2` quotient must be proved in Lean before
these coordinates are identified formally.

## Deterministic theorem target

Because the conservative margin is monotone, replace the existential frontier
with the single cutoff

```text
z = floor(sqrt(M)).
```

Target:

```text
TailEndpointUpper(M,z) < Reserve(M,1,z).
```

This is stronger than merely proving Goldbach and is not known from the finite
run.

## Exact square-cutoff tail

At `z=floor(sqrt(M))`, every tail composite is strictly above `M`.  If
`p=lpf(n)>z`, then

```text
n=p*q,
z<p<=q<2*p,
```

and `q` is prime.  Hence the unresolved tail is exactly a balanced semiprime /
prime-square Procession-of-Squares wedge.

With

```text
PP = prime/prime
PS = prime/tail-semiprime
CS = composite/tail-semiprime,
```

prove the exact identities

```text
Reserve_sq = PP + PS
Tail_sq    = PS + CS
Margin_sq  = PP - CS.
```

The last identity exposes, rather than solves, the missing inequality.

## Immediate Lean work

1. Finish `LPFMidpointParitySpace.lean`.
2. Finish `LPFStageTwoParityReduction.lean`.
3. Prove the `L=1` bridge from full reserve after `p=2` to the parity-rebased reserve.
4. Add `LPFTailSquareSemiprime.lean` proving the balanced-semiprime tail characterization.
5. Do not yet assert any numerical constant such as `0.854*sqrt(M)`.

## Falsification work

Run `mur_square_cutoff_adversarial_audit.py` on midpoint families selected
without Goldbach-witness information, especially prime midpoints and
prime-square boundary targets.  Prime midpoints maximize non-coalesced odd
prime obstruction classes and are therefore a natural adversarial family.

## Acceptance condition for the next research checkpoint

The next quantitative conjecture should be promoted only if:

```text
identity failures = 0
square-cutoff failures = 0 on the adversarial set
```

and a symbolic route to the inequality is identified.  Finite no-failure
alone is not promotion evidence.

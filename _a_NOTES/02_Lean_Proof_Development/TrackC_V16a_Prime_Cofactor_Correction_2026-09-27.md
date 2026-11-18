# Track C V16a: prime-cofactor proof repair

The submitted V16 manifest reports `prime_cofactor_compile_status=1`.
The delivered source hash matches the staged source. The two errors are
in the forward direction of the affine cofactor theorem: rewriting
`2*M-p` with its factorization also rewrote occurrences inside the
quotient and `freshTailGPFOwner` on the other side of the goal. Lean
then could not close the altered expression with `ac_rfl`, and both
printed V16 theorems contained `sorryAx`. The root module hash was
unchanged.

V16a first applies `hprod` only to the additive expression
`(2*M-p)+p`, using `congrArg`. It then rewrites `r` separately as the
LPF or quotient, so neither cofactor expression is accidentally
expanded by the product rewrite. The theorem statements and reverse
direction are unchanged.

The runner imports the successful V15a module and earlier compiled
stages directly. It does not import the failed V16 module. Its shell
syntax was checked; Lean compilation is pending locally.

Extract the `.lean` and `.sh` beside your Track C scripts and run:

```bash
bash run_trackc_prime_cofactor_v16a_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

Confirm `prime_cofactor_compile_status=0` and the two `#print axioms`
lines before using the equivalence in a later bound.

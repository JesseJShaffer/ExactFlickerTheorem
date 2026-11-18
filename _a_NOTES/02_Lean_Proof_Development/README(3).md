# Signature compile repair v1 — 2026-09-24

This package addresses the supplied Lean v4.35.0-rc2 build errors in two
files from Ledger-Lean-Batch2. Definitions and existing theorem statements
are unchanged. Proof bodies are corrected and one arithmetic helper is added.

## Corrections

1. `qr_div_mul_add_mod` explicitly puts multiplication in quotient-first order,
   using `Nat.mod_add_div` and commutativity. Decode, addition, multiplication,
   square, cube, and both direct-rebase carry steps use that identity.
2. Remove the redundant `dsimp` after the rebase definitions already unfold.
3. Quotient uniqueness expands `d*(q+1)` before linear arithmetic, so `omega`
   sees the exact product bounds. Remainder uniqueness rewrites the quotient.
4. First proper collision versus first owner is proved in both directions,
   explicitly transporting each earlier-stage noncollision/nondivisibility.
   Propositional `tauto` alone could not rewrite the quantified condition.

No mathematical claim, properness condition, domain or inequality is weakened.
No `sorry`, `admit`, axioms or `native_decide` were added.

## Run

```bash
python3 repair_and_build.py /home/js-one/FiberSpace
```

The script checks the package and both original source hashes before replacing
anything, backs up the originals, applies the two repairs, then runs `lake build`.
It does not alter the toolchain, manifest, or lake configuration. If you have
edited either source since the delivered batch, it stops and packages that file
for review instead of overwriting your changes. Re-running an already-applied
repair is supported. Upload the printed `.tar.gz` after success or failure.

The complete corrected Lean files and unified diffs are included.
Only packaging, Python syntax, and exact source/diff checks have been performed
here. **Lean compilation remains pending your local run.** These errors are from
the signature batch, not evidence that the newer Shield batch has compiled.

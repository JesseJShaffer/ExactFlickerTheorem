# Twin-Flicker T5 — Exact Cofactor-Space Mask Reference Checkpoint

**Date:** 2026-10-06
**Basis:** randomized T4R 1B + 10B stage ledgers
**Reference selection seed:** 20261006
**Exact cofactor events audited:** 35

## Canonical cofactor-space formulation

For a stage prime q, every candidate rail is represented by a prime cofactor p>=q.
Modulo 3 fixes the unique +2 orientation.  For each earlier prime ell>=5, p is
already nonzero modulo ell, and the opposite endpoint excludes exactly one additional
nonzero residue:

- `qp-2` orientation: `p == +2*q^{-1} (mod ell)` is forbidden;
- `qp+2` orientation: `p == -2*q^{-1} (mod ell)` is forbidden.

Thus the complete local capacity is exactly `(ell-2)/(ell-1)`.

## Exact local discrepancy

Let C_- be the cofactor population before ell, M_ell the count in the one forbidden
residue, and C_+=C_--M_ell.  Then

`J_ell = (ell-1) C_+ - (ell-2) C_-`

reduces identically to

`J_ell = C_- - (ell-1) M_ell`.

This is the exact one-residue occupancy discrepancy.

With `A=prod(ell-2)` and `B=prod(ell-1)`,

`E = B*C - A*C0`

satisfies

`E_new = (ell-2) E_old + B_old J_ell`.

## Exact acceptance gates
- `all_ledger_rail_reconstructions_already_exact`: **True**
- `all_selected_candidate_counts_match`: **True**
- `all_selected_survivor_counts_match`: **True**
- `all_local_forbidden_residues_nonzero`: **True**
- `all_orientation_residue_classifiers_match`: **True**
- `all_local_J_single_residue_identities`: **True**
- `all_exact_integer_recurrences`: **True**
- `all_direct_exact_discrepancy_checks`: **True**
- `all_final_exact_comparisons_match`: **True**
- `all_exact_discrepancy_signs_match_float_diagnostic`: **True**

## Cross-scale global relationship (candidate rails >=50)

| Source | Ledger stages | q range | Populated stages | H mean | H std | mean R/(CD) | median R/(CD) | corr(G, -qE_float) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1B | 103,176 | 179–31,237 | 1,553 | -0.0457 | 0.9124 | 0.9898 | 0.9883 | 0.7677 |
| 10B | 212,535 | 509–98,491 | 909 | 0.0838 | 0.9178 | 1.0187 | 1.0163 | 0.8896 |

Here

`H=(R-CD)/sqrt(CD(1-D))`

is only a scale diagnostic; the exact theorem-facing discrepancy is the integer E.

## Population stability

| Source | C minimum | stages | H mean | H std | max |H| | max |Z| |
|---|---:|---:|---:|---:|---:|---:|
| 1B | 10 | 23,147 | -0.0174 | 0.9481 | 4.2363 | 8.1298 |
| 1B | 20 | 9,828 | -0.0213 | 0.9440 | 3.9835 | 7.9454 |
| 1B | 50 | 1,553 | -0.0457 | 0.9124 | 3.0594 | 5.4733 |
| 1B | 100 | 358 | -0.0176 | 0.8360 | 3.0594 | 4.7860 |
| 10B | 10 | 25,415 | -0.0040 | 0.9604 | 4.6206 | 8.4691 |
| 10B | 20 | 8,759 | 0.0193 | 0.9391 | 4.0737 | 6.6853 |
| 10B | 50 | 909 | 0.0838 | 0.9178 | 2.7983 | 4.4872 |
| 10B | 100 | 135 | 0.1674 | 0.8378 | 2.4619 | 2.7014 |

## Exact selected-event mask audit

The 35 selected events combine deterministic extremes
with q-stratified random selections from both ledgers.

Across **5,570 exact ell-mask stages**:

- positive local J stages: **4,994**;
- negative local J stages: **566**;
- zero local J stages: **10**;
- every direct candidate count matched the ledger;
- every final cofactor-mask survivor count matched R_q;
- every orientation-specific residue classifier matched the direct neighbor divisibility mask;
- every exact integer recurrence matched.

Because `J=C-(ell-1)M`, a no-hit ell-stage contributes the small positive remainder
`J=C`; when one or more cofactors occupy the forbidden residue, the negative correction
is an exact multiple of `ell-1`.  This makes the source of each finite-window excursion
explicit in cofactor space.

## Relationship back to Flicker

The T3/T4 local gain decomposes as

`G_q = (2S_q - q C_q D(q)) - q (R_q - C_q D(q))`.

The second term is precisely the cofactor rail discrepancy transported back into
pair space.  In the populated C>=50 regime its correlation with the observed G_q is
about **0.768 at 1B** and **0.890 at 10B** in the current randomized ledgers.

## Recommended Lean path

1. Define the prime-cofactor rail map `p -> (qp-2,qp)` or `(qp,qp+2)` from mod 3.
2. Prove the orientation is unique for q,p>3.
3. For ell<q prove `p mod ell != 0` and derive the unique forbidden nonzero residue
   `+/-2*q^{-1} mod ell`.
4. Prove the local cardinality `ell-2` among the `ell-1` nonzero residues.
5. Define `C_before`, `M_ell`, `C_after` and prove
   `J_ell = C_before - (ell-1) M_ell`.
6. Prove the cumulative exact recurrence
   `E_new = (ell-2)E_old + B_old J_ell`.
7. Bridge final cofactor survivors bijectively back to the stage-q rail removals R_q.

After these exact lemmas are in the kernel, the remaining density study can focus
specifically on bounding the sequence of one-residue occupancy terms M_ell over finite
prime-cofactor windows.

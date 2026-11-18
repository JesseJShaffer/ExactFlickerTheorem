# Batch 109 — V69 Lean Handoff: Odd CRT Lift and Physical Owner Quotient

**Mathematical inputs:** Batch 108 resonance-isolated asymmetric triple set, cube-root and square-root horizons, the compensated identity G=L₂−C_z and K=N21square+3*N22. **Source strategy:** create new versioned Lean modules with read-only prior module provenance. **Verification strategy:** compile with `lake build`, inspect `#print axioms`, preserve logs, and reconcile exact finite fixtures.

## Definitions

`qSet E : Finset ℕ` = tail primes z<q≤H; `resonanceTriples E u w` is the archived Batch 108 owner `Finset` with exact prime support on exceptional phases; `oddOwnerTriples E u w := (resonanceTriples E u w).filter (fun τ => Odd τ.r)`.

`orientedAnchor : Triple → ℕ := fun τ => τ.q*τ.r`;
`physicalAnchor E τ := min (orientedAnchor τ) (E - orientedAnchor τ)` (with a proof that `orientedAnchor τ<E` before natural subtraction). `orientedOwners E u w := (oddOwnerTriples E u w).image orientedAnchor`, and `physicalOwners E u w := (oddOwnerTriples E u w).image (physicalAnchor E)`.

`D109 E u w := (physicalOwners E u w).card`;
`K E := N21square E + 3*N22 E`;
`B109 E u w := D109 E u w + K E`.

For generic q≠s with s∤E, define `genericRoot E q s`, `oddLiftResidue E q s : ZMod (2*s)` or a Nat representative, and `physicalPrefixCount` with integer floor division. Use `Int.ediv` for negative numerators in the signed prefix expression, and explicit bounds for Nat subtraction.

## Staged Lean theorem sequence

| Order | Proposed theorem name | Proof dependencies | Track |
|---:|---|---|---|
| 1 | `tail_primes_odd` | z≥2, prime q>z | A |
| 2 | `prime_supported_multiplier_odd` | r∈Q | C |
| 3 | `odd_owner_sub_B108` | Finset filter subset | BC |
| 4 | `generic_root_prime_inverse` | ZMod prime invertibility | B |
| 5 | `generic_root_unique_odd_lift` | CRT mod s and 2 | B |
| 6 | `odd_lift_mod_two_s` | odd residue existence/uniqueness | B |
| 7 | `odd_crt_prefix_floor_exact` | Int.ediv floor lattice | B |
| 8 | `odd_crt_discrepancy_lt_one` | division-with-remainder | B/BC |
| 9 | `odd_crt_root_ceiling` | interval block partition | BC |
| 10 | `generic_owner_physical_interval_upper` | t>H rearrangement | BC |
| 11 | `owner_anchor_at_most_two_tail_factors` | tail omega≤2 | C |
| 12 | `owner_cofactor_at_most_two_tail_factors` | tail omega≤2 | C |
| 13 | `oriented_fiber_card_le_four` | product of anchor choices | C/BC |
| 14 | `odd_owner_oriented_image` | Finset.image | C |
| 15 | `oriented_owner_cancel_identity` | fiber cardinality binomial ≤4 | BC |
| 16 | `physical_mirror_projection` | min x (E-x) | B |
| 17 | `physical_fiber_card_le_eight` | at most two orientations | B/BC |
| 18 | `physical_owner_cancel_identity` | binomial ≤8 | BC |
| 19 | `physical_image_le_oriented_image` | Finset.card_image_le | BC |
| 20 | `B109_nested_le_B108` | odd subset, two image steps | BC |
| 21 | `B109_zero_eq_two` | r odd, p=2 already excluded | A/BC |
| 22 | `B109_antitone_u` | Finset filtering | BC |
| 23 | `B109_antitone_w` | Finset filtering | BC |
| 24 | `physical_orientation_unique_at_ustar` | prime support of r | B/C |
| 25 | `physical_orientation_unique_at_z` | prime long cofactor t>H | B/C |
| 26 | `B109_full_eq_Cz` | exact long-owner class | BC |
| 27 | `B109_Cz_le_B108` | owner injection and projection | BC |
| 28 | `G_ge_L2_sub_B109` | signed capacity identity, cast to ℤ | F |
| 29 | `goldbach_of_B109_margin` | positive integer witness count | F |
| 30 | `generic_lattice_ceiling_target_only` | sum of ceil(physical interval/2s), resonance bound | B/BC |

## Proof obligations for constructive infinity closure

Define explicitly `u_selected(E), w_selected(E)` and threshold `E0`; prove `L2_lower(E)≤L₂(E)` and `B109(E;u_selected(E),w_selected(E))≤B109_upper(E)`. Then prove `L2_lower(E)>B109_upper(E)` for every even E≥E0. Certify E∈[4,E0) with finite decision procedures and independent proof certificates.

## Regression checks and installation integrity

- Verify E=154 and 182 (diagonal fourth-hit fixtures), 432 (prime-square fixture), 10000, 100000, 1000000, 2000000, 5000000 and 10000000.
- Verify 4 extended physical targets E=20000002, 29000002, 41000002, 56000002, including exact terminal identities.
- Compare 11,868 cutoff rows of the two independent enumeration variants and 13,760 signed floor records.
- Preserve the original kernel and install staged versioned modules only after route inspection; run `lake build` and `#print axioms`, retaining build and import logs.
- Keep batch compute within 570 seconds and memory under 8 GiB, with trace output and SHA-256 manifest.

**Formal stage:** theorem interfaces prepared for Sol/V69 installation and kernel checks. The accompanying independent arithmetic audits provide target-indexed regression fixtures.

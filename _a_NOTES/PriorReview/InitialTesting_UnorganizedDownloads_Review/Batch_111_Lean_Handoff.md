# Batch 111 — Native Lean V70/V71 / Track BC Arithmetic Handoff

**Status:** staged theorem statements and arithmetic derivations.  
**Receiving kernel:** FiberSpace-Oct15_v70 with staged V71 C4 host accepted and V71 C5 source prepared, per October 16 LedgerLog.  
**Axiom and compilation receipts:** to be recorded on receiving host after staging; protect existing source hashes.  
**Budget:** ≤570 sec, 7.5 GiB process PSS, 1 GiB host reserve, 2 Lean threads, as reported by V71 C5 handoff.

## Definitions

Reuse Batch 110 retained triples and exact `physicalKey E τ := min (τ.q*τ.r) (E-τ.q*τ.r)` with proved positivity. Define the unordered fiber `ownerFiber E u w x : Finset Triple`, the label projections `τ.q`, `τ.s`, and `orientation E τ`. Define `ownerPairEdges` as unordered distinct retained triples over one physical key; define `sharedShortEdges`, `sharedLongEdges`, and `crossOrientationEdges` by equality of q, equality of s, and difference of orientation. Counts `CS`, `CT`, `CX`, and `Cedge` are Nat cardinalities; `A1`, `A2`, `N4`, `U4geom` come from the Batch 110 theorem interface. Carry the prior exceptional resonance prime guard exactly.

## Stage order and target theorem interfaces

| Order | Proposed theorem | Proof construction | Track |
|---:|---|---|---|
| 1 | `b111_retained_owner_fiber_size_spectrum` | Reuse Batch 110 physical spectrum | C/BC |
| 2 | `b111_two_orientations_card_le_two` | Short-long owner disjointness | B/BC |
| 3 | `b111_four_owner_rectangle_shape` | Two-row/two-column incidence rigidity | C/BC |
| 4 | `b111_distinct_edges_partition` | Pair relations on distinct q,s,orientation | C/BC |
| 5 | `b111_double_owner_exactly_one_edge` | Cases q agreement, s agreement, or opposite orientation | BC |
| 6 | `b111_quadruple_two_short_edges` | Full 2×2 rectangle | C/BC |
| 7 | `b111_quadruple_two_long_edges` | Full 2×2 rectangle | C/BC |
| 8 | `b111_quadruple_two_diagonals` | Six pairs split 2+2+2 | BC |
| 9 | `b111_second_collision_eq_edges_add_twice_four` | Finite fiber sum for multiplicity 0,1,2,4 | BC |
| 10 | `b111_physical_count_eq_raw_sub_edges_add_four` | Batch 110 exact D=A1−A2+3N4 substitution | BC/F |
| 11 | `b111_twice_four_le_short_edges` | Each quadruple gives two short edges | C/BC |
| 12 | `b111_twice_four_le_long_edges` | Each quadruple gives two long edges | C/BC |
| 13 | `b111_fourfold_four_le_edge_total` | Four cardinal rectangle edges | BC |
| 14 | `b111_four_owner_le_joint_ceiling` | Min of certified capacity ceilings | BC |
| 15 | `b111_edge_upper_bounds_physical` | Exact D formula and N4 ceiling | BC |
| 16 | `b111_new_hybrid_upper_bounds_physical` | Minimum of quadratic and edge upper bounds | BC |
| 17 | `b111_hybrid_le_batch110_hybrid` | Arithmetic dominance using A2=Cedge+2N4 | BC |
| 18 | `b111_l2_margin_implies_goldbach_fiber_nonempty` | Exact C_z and inherited compensated identity | F |
| 19 | `b111_constructive_cutoff_margin` | Explicit u(E),w(E),E0 plus independent L_min/U_max | A/B/BC/F |
| 20 | `b111_finite_complement_and_E4` | Certified finite carrier and E=4 wrapper | F |

For signed capacity use `Int`/`ℤ`; for `Nat` ceilings and floors prove subtraction guards before rewriting. Preserve the exact native carrier and distinguished diagonal. Ensure all theorem names and source paths align with the currently registered Lake routes and the V71 C4/C5 interfaces.

## Regression witnesses

| E | u | w | Batch 111 strict margin | Verification |
|---:|---:|---:|---:|---|
| 100,000 | 0 | 0 | +93 | Independent direct and CRT matched |
| 100,000 | 3 | 0 | +362 | Independent direct and CRT matched |
| 100,000 | 5 | 0 | +472 | Independent direct and CRT matched |
| 100,000 | 7 | 0 | +535 | Independent direct and CRT matched |
| 1,000,000 | 0 | 0 | -2977 | Independent direct and CRT matched |
| 1,000,000 | 3 | 0 | +6 | Independent direct and CRT matched |
| 1,000,000 | 5 | 0 | +1220 | Independent direct and CRT matched |
| 1,000,000 | 7 | 0 | +1903 | Independent direct and CRT matched |
| 5,000,000 | 0 | 0 | -19797 | Independent direct and CRT matched |
| 5,000,000 | 3 | 0 | -5537 | Independent direct and CRT matched |
| 5,000,000 | 5 | 0 | +127 | Independent direct and CRT matched |
| 5,000,000 | 7 | 0 | +3529 | Independent direct and CRT matched |
| 56,000,002 | 0 | 0 | -311483 | Independent direct and CRT matched |
| 56,000,002 | 3 | 0 | -161156 | Independent direct and CRT matched |
| 56,000,002 | 5 | 0 | -101290 | Independent direct and CRT matched |
| 56,000,002 | 7 | 0 | -66003 | Independent direct and CRT matched |
| 56,000,002 | 86 | 0 | +38214 | Independent direct and CRT matched |

## Acceptance record

Generate individual theorem `#print axioms`, source hashes, full Lake build receipts, receiving-kernel toolchain proof, importing consumer derivations, and no-change checks for protected kernel paths. A user-operated pinned host build supplies the acceptance evidence for these staged interfaces. All predecessor Drive artifacts remain preserved.

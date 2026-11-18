# Batch 108 — V69 Lean Handoff (Tracks A, B, C, BC, F)

**Input lineage:** Batch 107 asymmetric owner wheel; Batch 108 resonance-collapsed long-owner function. **Formal status:** fully specified arithmetic theorems prepared as staged Lean modules; compiler/audit logs will be recorded upon installation in the current kernel branch.

## Lean definition interfaces

For even E≥6, define `cubeCeil`, `tailH := Nat.sqrt (E-3)`, `tailPrimeSet`, `tailDivisorSet := {s∈Q | s∣E}`, `smallPrimorial`, `uStar := Nat.sqrt H`.

Let `dualOwnerTriples` be the Batch 107 owner Finset with variables `(q,r,s)`; define `genericOwnerTriples` by `q≠s`, `s∤E`. Define `resonancePairs` as `(s,p)` with `s∈Q`, `s∣E`, `p∈Q`, `p≠s`, `E/s>p`, `t=E/s-p>H`, and `Nat.Coprime t (smallPrimorial w)`. Count it by `R108 E w`.

Define `D108 E u w := (genericOwnerTriples E u w).card + (resonancePairs E w).card`. Let `B108 E u w := D108 E u w + N21square E + 3*N22 E`. Every Nat subtraction uses an explicit lower-bound hypothesis on its minuend; use `Int.ediv` for signed physical-floor formulas.

## Staged theorem dependencies

| Order | Lean theorem specification | Method / dependency | Track |
|---:|---|---|---|
| 1 | `tail_divisors_card_le_two` | Three q>z factors exceed E | A/C |
| 2 | `tail_omega_le_two` | Tail exponent product | C |
| 3 | `shared_owner_iff_dvd_target` | Mod-q reduction | B |
| 4 | `external_owner_root` | Field inverse modulo prime s | B |
| 5 | `target_divisor_root_zero` | s∣E ⇒ r≡0 mod s | B |
| 6 | `prime_dvd_prime_iff_eq` | Prime factor rigidity | C |
| 7 | `target_resonant_prime_multiplier_eq` | q≠s, s∣E, prime r ⇒ r=s | B/C |
| 8 | `shared_owner_factor_formula` | t=E/q−r | C |
| 9 | `target_owner_factor_formula` | t=E/s−q | C |
| 10 | `resonance_pair_bijection` | Map exceptional prime-supported triples ↔ (s,p) | B/C |
| 11 | `resonance_wheel_card_exact` | Finset sum over T_E×Q\{s} | B/BC |
| 12 | `resonance_card_upper` | R≤|T_E|·(|Q|−1) | BC |
| 13 | `resonance_card_upper_two` | |T_E|≤2 | BC |
| 14 | `resonance_antitone_w` | Primorial set nesting | BC |
| 15 | `D108_eq_generic_add_resonance` | Finset partition | C/BC |
| 16 | `D108_le_D107` | Subset/exact composite removal | C/BC |
| 17 | `N21large_le_D108` | Exact prime owner injection | C |
| 18 | `D108_antitone_u` | Generic sieve nesting | BC |
| 19 | `D108_antitone_w` | Both cofactor sieve parts | BC |
| 20 | `D108_at_ustar_eq_V106` | Full multiplier primality | C |
| 21 | `D108_at_full_eq_N21large` | Full cofactor primality | C |
| 22 | `B108_between_Cz_B107` | Weighted compensation identity | BC |
| 23 | `G_ge_L2_sub_B108` | Signed capacity, cast to ℤ where needed | BC/F |
| 24 | `goldbach_of_B108_margin_pos` | G≥L2−B108 | F |
| 25 | `resonance_full_cutoff_small_even_goldbach` | E/s even, t=E/s−p prime | F |
| 26 | `generic_root_uniform_bound_target` | Construct root-discrepancy bound for generic population | B/BC |

## Arithmetically verified regression fixtures

Use 154, 182, 432, 572, 962, 10,000, 100,000, 1,000,000, 10,000,000, 10,500,002, 12,500,002, 15,000,002, 18,000,002. Compare exact fields in the new CSVs with predecessor B107, full physical oracle, and independent resonance closed forms. Assert 11,756 direct↔CRT cutoff equalities and 1,961 scalar resonance rows.

## Main constructive theorem target

Find explicit E0 and admissible target-only functions u(E),w(E) with verified arithmetic bounds

`lowerL2 E ≤ L2 E`, `Dgen E (u E) (w E) ≤ upperGeneric E`, `R E (w E) ≤ 2 * max(0, |Q|-1)`,

and `lowerL2 E > upperGeneric E + 2*max(0,|Q|-1) + N21square E + 3*N22 E` for every even E≥E0. The finite range E<E0 uses standalone exact arithmetic certificates, including E=4=2+2.

## Installation controls

Stage under fresh versioned module names; inspect custom source routing before insertion; preserve original kernel; run full `lake build`, source scans for axioms/placeholders, and `#print axioms` on every exported theorem; retain console logs and digests. Resource limits: ≤570 seconds for finite audits and <8 GiB expected RAM.

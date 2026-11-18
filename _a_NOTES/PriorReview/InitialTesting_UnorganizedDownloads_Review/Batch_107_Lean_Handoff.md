# Batch 107 — Lean V69 / Tracks A, B, C, BC, F Handoff

**Status:** exact arithmetic theorem specifications and regression fixtures. **Kernel integration:** new modules only, after source-routing inspection. **Axiom checks:** performed on future staged compiled modules with #print axioms.

## Finite definitions

`cubeCeil E`, `tailBound E := Nat.sqrt (E-3)`, `tailPrimeSet E` and `smallPrimorial x`. Fix `E : ℕ` even and E≥6. `uStar E := Nat.sqrt (tailBound E)`. Define `dualOwnerTriples E u w : Finset (ℕ × ℕ × ℕ)` with `(q,r,s)` such that q,s∈Q(E), `q<r≤H`, b=E−q*r positive, `s∣b`, quotient `t=b/s>H`, `Nat.Coprime r (smallPrimorial u)`, and `Nat.Coprime t (smallPrimorial w)`.

`D107 E u w := (dualOwnerTriples E u w).card` and `B107 E u w := D107 E u w + N21square E + 3*N22 E`.

## Staged theorem program

| # | Suggested Lean theorem | Obligation | Track |
|---:|---|---|---|
| 1 | `tail_H_lt_cubeSquare` | H<z², u*=sqrt(H)<z | A |
| 2 | `multiplier_prime_iff_sieve` | z<r≤H, prime r iff coprime r P_{u*} | A/C |
| 3 | `long_cofactor_prime_iff_sieve` | H<t<z², prime t iff coprime t P_z | C |
| 4 | `dual_owner_finset` | Finite physical index set | C |
| 5 | `dual_owner_antitone_u` | u≤u′≤z gives D(u′,w)≤D(u,w) | BC |
| 6 | `dual_owner_antitone_w` | w≤w′≤z gives D(u,w′)≤D(u,w) | BC |
| 7 | `dual_owner_eq_B105_diagonal` | D(w,w)=Ulong105(w) | B/BC |
| 8 | `dual_owner_eq_V106_full_r` | D(u*,w)=V106(w) | C/BC |
| 9 | `dual_owner_eq_N21large` | D(u*,z)=N21large | C |
| 10 | `dual_owner_ge_N21large` | D(u,w)≥N21large | BC |
| 11 | `B107_ge_Cz` | B107≥C_z | BC |
| 12 | `B107_exact_terminal` | B107(u*,z)=C_z | BC |
| 13 | `goldbach_of_B107_positive` | L2>B107 implies physical G>0 | F |
| 14 | `local_forbidden_residue_both` | p≤min(u,w): p−2+δ | B |
| 15 | `local_forbidden_residue_one` | min<p≤max: p−1 | B |
| 16 | `dual_local_CRT_product` | product over p≤max(u,w) | B |
| 17 | `external_owner_period_card` | q≠s gives K reduced in sPmax | B |
| 18 | `shared_owner_period_card` | q=s|E gives sK; q=s∤E gives 0 | B/C |
| 19 | `physical_prefix_floor_exact` | exact signed-floor sum over CRT allowed residues | B/BC |
| 20 | `physical_prefix_uniform_upper` | kW+min(W,h) ceiling | BC |
| 21 | `physical_prefix_uniform_lower` | kW+max(0,h−(M−W)) floor | BC |
| 22 | `dual_axis_removed_union` | exact two-axis removed-fiber inclusion–exclusion | C/BC |
| 23 | `B107_physical_G_lower` | G≥L2−B107 | F |
| 24 | `B107_anti_shield_owner_bridge` | Connect double-tail capacity to existing physical CRT certificate | BC/F |

## Numerical regression fixtures

Use E=154 (four-hit diagonal), 182 (diagonal), 396 (shared owner), 432 (prime square), 442 (target-divisor), 10000, 100000, 1000000, 2000000, 5000000, 10000000. Match `Batch_107_Asymmetric_Cutoffs.csv`, `Batch_107_Direct_CRT_Crossaudit.csv` and `Batch_107_Local_Period_Oracle.csv`; acceptance population includes every even 6..1000.

## Arithmetic formalization notes

- Encode E−q*r only with the premise q*r<E, avoiding truncated Nat subtraction.
- For the physical-prefix formula, encode signed floors as ℤ division; use `Int.ediv` and proofs of positive modulus.
- `q=s` resonance and `q≠s,s|E` belong in separate branches.
- The local wheel density uses *all* residue classes modulo sPmax because the two-axis sieve may include one-sided cofactor exclusions; reduce to units only after explicitly imposing coprimality on r through the applicable prime range.
- Distinguish the arithmetic proof statements (valid over all E) from kernel compilation claims (to be recorded on installation).
- Stage in fresh versioned files; record source routing, complete build log, axiom and placeholder scan and integration checksum.

## Uniform capacity lemma target

Construct explicit E0, u(E)≤u*(E), w(E)≤z(E) and unconditional arithmetic bounds 

`L2(E) ≥ lower(E)` and `B107(E;u(E),w(E)) ≤ upper(E)`

such that `lower(E)>upper(E)` for every even E≥E0. Retain exact finite E<E0 certificates, including E=4.

# Track F ES12A accepted checkpoint — 2026-10-08

**ES12A v0.12.1 is accepted. Full ES12 remains open.** The uploaded kernel build was independently reviewed against the delivered source and manifest. All 294 foundation reports match by declaration, order and permitted foundations. This checkpoint records the accepted local depth-compatibility subgate and the remaining universal proof goal.

## Accepted build and evidence

| Field | Verified value |
| --- | --- |
| Track / gate | F / ES12A |
| Package | `5UP_TrackF_ES12A_v0_12_1` |
| Lean source | `TrackF_ES12A_OwnerDepthCompatibility.lean` |
| Reviewed kernel | `FiberSpace-Oct6_Combined_v2` |
| Kernel directory | `/home/js-one/Fork/FiberSpaceCombined` |
| Toolchain | `leanprover/lean4:v4.35.0-rc3` |
| Build time, UTC | 2026-10-08 07:41:49.361891 UTC |
| Build time, America/Phoenix | 2026-10-08 00:41:49.361891 MST |
| Evidence stamp | `20261008T074149361891Z` |
| Runner / Lean exit codes | 0 / 0 |
| Expected / observed foundation reports | 294 / 294 |
| Inherited ES11 / new ES12A reports | 264 / 30 |
| Missing / unexpected / duplicate reports | 0 / 0 / 0 |
| Compiler errors / recovery-placeholder evidence | 0 / 0 |
| Disallowed foundations / source-policy violations | 0 / 0 |
| Panic / unsafe / recursion / heartbeat evidence | 0 / 0 / 0 / 0 |
| Observed foundations | `propext`, `Classical.choice`, `Quot.sound` |
| Build elapsed time | 35.554 seconds |
| Peak aggregate process-group RSS | 7,690,371,072 bytes |
| Resource policy | 6 CPU cores; 8,000,000,000 bytes aggregate RSS; 14,400 seconds |
| Resource-limit termination | None |

User-side evidence directory:

```text
/home/js-one/Downloads/5UP_TrackF_ES12A_v0_12_1/build-results/20261008T074149361891Z
```

Reviewed attachments: `TrackF_ES12A_build(1).log` and `TrackF_ES12A_summary(1).json`. These correspond to the runner's `TrackF_ES12A_build.log` and `TrackF_ES12A_summary.json` in the evidence directory. Acceptance comes from this uploaded kernel run; the review environment did not perform a separate Lean build.

Independent review confirmed the source hash, exact ordered audit list, every report's permitted foundations, agreement of log headers with the summary, resource compliance, and unchanged kernel configuration hashes relative to accepted ES11. All 264 inherited foundation reports also match ES11's declaration names and foundation lists.

The log retains dependency-local-change notices and non-fatal linter/deprecation warnings. They did not reject this build. The configuration comparison covers the three files listed in the provenance section; it is not a claim that the entire dependency working tree was byte-identical.

## Checkpoint ancestry and correction

| Stage | Package | Status | Foundation reports |
| --- | --- | --- | --- |
| ES10 | `5UP_TrackF_ES10_v0_10_2` | Accepted baseline | 210 |
| ES11 | `5UP_TrackF_ES11_v0_11_1` | Accepted parent | 264 |
| ES12A first build | `5UP_TrackF_ES12A_v0_12_0` | Rejected at `20261008T073304517161Z` | 294 observed; six contaminated reports |
| ES12A corrected build | `5UP_TrackF_ES12A_v0_12_1` | Accepted at `20261008T074149361891Z` | 294 clean reports |

The first ES12A build contained five calls to unavailable `Finset.not_mem_empty`. Each was replaced by `simp at` the empty-membership hypothesis. Five local proof lines changed. All theorem statements, definitions, other Lean source and audit declarations were preserved; the runner revision changed its package identifier. Rejected evidence and `PROOF_CORRECTIONS.patch` remain inside v0.12.1 for provenance. The accepted build validates the corrected branches and the affected dependent theorem.

The accepted ES11 source is `TrackF_ES11_ExactCountercaseOccupation.lean`, SHA-256 `b54a24e6f38d04d81a38e4d82ea8dcd26f4ff8e40c87180577d03fd442b7520b`. ES11 supplies the exact countercase occupation decomposition by species, first-owner/cofactor state, full prime-exponent profile, greatest prime factor and residual phase.

## What ES12A proves

For a physical radius, the endpoints `L = M - R` and `U = M + R` satisfy `L + U = 2 * M`. At a common supported prime `p`, let their exact depths be `e` and `f`.

| Endpoint depths | Necessary target condition |
| --- | --- |
| Any `e, f` | `p ^ min e f` divides `2 * M`. |
| `e < f` | The target has exact scale depth `e` at `p`. |
| `f < e` | The target has exact scale depth `f` at `p`. |
| `e = f` | The common prime power divides the target; additional cancellation depth remains possible. |

These laws transport to every shared-prime entry of the full native exponent profiles, and to common first-owner states. Occupation cells with incompatible proposed profiles, missing required target divisibility, or unequal-depth target mismatches are proved empty. Every realized non-PP occupation label satisfies the local profile-depth condition under `3 ≤ M`.

The source defines `ExponentPairCompatible`, `ProfileDepthCompatible` and `NonPPOccupationGap`. A gap means some physical radius belongs to none of the actual realized non-PP occupation cells.

The accepted closing interface is:

```lean
NonPPOccupationGap M d ↔ (primePrimeCell M).Nonempty
```

This equivalence holds for arbitrary natural `M` and `d`. Changing the phase modulus preserves the gap property. The accepted strict occupation-sum equivalence is:

```lean
(∑ label ∈ realizedNonPPOccupationLabels M d,
  (nonPPOccupationCell M d label).card) < (M - 1) / 2
  ↔ NonPPOccupationGap M d
```

The Goldbach bridge retains both explicit hypotheses:

```lean
theorem goldbach_nonempty_of_occupation_gap {M d : ℕ}
    (hM : 3 ≤ M) (hGap : NonPPOccupationGap M d) :
    (UnitProgression.goldbachSet M).Nonempty
```

These accepted equivalences identify the remaining existence statement. They do not construct an occupation gap for every midpoint.

## Finite arithmetic evidence

The package retains `ARITHMETIC_VALIDATION.json` and `audit_es12a_compatibility.py`. This independent finite audit was unchanged by the five-line correction and was not rerun during this checkpoint review.

| Audit quantity | Result |
| --- | --- |
| Midpoints tested | 3–2000 inclusive: 1,998 midpoints |
| Physical rows | 999,000 |
| Shared-prime depth pairs | 203,025 |
| Equal / unequal depth pairs | 125,832 / 77,193 |
| Common-owner rows | 139,596 |
| Non-PP rows | 912,149 |
| Non-PP rows with disjoint prime supports | 722,607 |
| Independently generated exponent-sum stress cases | 20,000; seed `51112` |
| Tested midpoints with an actual occupation gap | 1,998 |

Controls retain equal-depth cancellation (`3 + 15 = 18`), the unequal-depth minimum (`3 + 9 = 12`), disjoint-support composite squares (`9 + 25 = 34`), and a shared prime beyond differing first owners (`15 + 25 = 40`). These are finite evidence, separate from the universal proof obligation.

## Remaining ES12 obligation and next work

**Full ES12 remains open.** The precise remaining research goal is:

```lean
∀ M : ℕ, 3 ≤ M → ∃ d : ℕ, NonPPOccupationGap M d
```

This is a research goal, not a declared axiom or an unproved theorem in the accepted module. A universal proof would discharge the accepted Goldbach bridge on the stated domain.

The next mechanism must supply an independently proved global relation among occupied cells that forces an uncovered physical radius. It must account for both shared-support and disjoint-support endpoint pairs. All actual profiles in the tested range satisfy the local law, so filtering realized labels by that law removes no actual occupation. The large disjoint-support branch also lies outside the shared-prime restriction.

Candidate directions retained from the research plan include owner-spectrum transfer, GPF rail organization, square activation and a cross-cell phase-return argument. Another equivalent form of the gap, a recount of singleton labels, or a change of phase coordinates alone does not prove universal existence. No global capacity assumption has been added to ES12A.

Resume from accepted v0.12.1 and the ES11 decomposition. State the proposed global theorem and its hypotheses, check both support branches, and prove the new arithmetic relation before claiming full ES12 closure.

## Reproduce the accepted gate

```bash
cd ~/Downloads
unzip -o 5UP_TrackF_ES12A_v0_12_1.zip
cd 5UP_TrackF_ES12A_v0_12_1
bash run_trackf_es12a.sh ~/Fork/FiberSpaceCombined
```

Expected audit count: **294**. The standalone package targets the existing kernel and requires no kernel configuration edits. A future source revision should receive a new version and a fresh acceptance record.

## SHA-256 provenance

| Artifact | SHA-256 |
| --- | --- |
| Accepted ES12A source | `46574d092390dc81a9351e619e0d784c31a111dae81aefd965cea043d649d7f4` |
| Delivered v0.12.1 ZIP | `77802e522659e9d09e43004008b020e8ba8685ca72e4cda5bc24fdd98e0e8651` |
| Uploaded accepted build log | `e51130f167ea6a566c2733e2900f08fe71c15d81ce5c5d13b585327d0e14d010` |
| Uploaded accepted summary | `af7a7f0e0e34adee058d834996e91d3a6601ac44046d6ce4c8d41a8422ed76a5` |
| Kernel `lean-toolchain` | `fe01b15878e13f2e8ea907e8fa578aa59cca379a189394a60b7048045537f19f` |
| Kernel `lake-manifest.json` | `f8402d76ff2ca9dbf46eff9a3e37ff1ddcda4c8400148d8f454c0846a602a8fc` |
| Kernel `lakefile.toml` | `36a1e46ec267f69eac008d26e72cf04612b59a15274b39332aec6223d2658b8d` |

## New accepted theorem inventory

All names below are in `FiveUP.TrackF.ExactSpecies`. These are the 30 additions after the 264 ES11 audit declarations. The complete 294-name list remains in `package_manifest.json` and the source audit block.

1. `exactScaleDepth_add_of_lt`
2. `exactScaleDepth_add_of_gt`
3. `exactScaleDepth_sum_compatible`
4. `nativeExponentAt_sum_compatible`
5. `common_native_prime_mem_sum_support`
6. `nativeExponentAt_add_of_lt`
7. `nativeExponentAt_add_of_gt`
8. `physical_endpoint_sum`
9. `physical_native_exponent_pair_compatible`
10. `physical_native_exponent_target_of_lt`
11. `physical_native_exponent_target_of_gt`
12. `physical_shared_prime_dvd_target`
13. `physical_not_shared_prime_of_not_dvd_target`
14. `physical_profiles_depth_compatible`
15. `occupationCell_exposes_profile_depth_compatibility`
16. `occupationCell_exposes_target_depth_of_lt`
17. `occupationCell_exposes_target_depth_of_gt`
18. `occupationCell_empty_of_profile_depth_incompatible`
19. `occupationCell_empty_of_min_depth_power_not_dvd`
20. `occupationCell_empty_of_target_depth_mismatch_lt`
21. `occupationCell_empty_of_target_depth_mismatch_gt`
22. `occupationCell_exposes_common_owner_depth`
23. `occupationCell_empty_of_common_owner_depth_incompatible`
24. `realizedNonPPOccupationLabels_depth_compatible`
25. `occupation_gap_iff_primePrimeCell_nonempty`
26. `occupation_gap_independent_of_phase`
27. `goldbach_nonempty_of_occupation_gap`
28. `goldbach_countercase_excludes_occupation_gap`
29. `physical_card_eq_primePrime_add_nonPP`
30. `occupation_sum_strict_iff_gap`

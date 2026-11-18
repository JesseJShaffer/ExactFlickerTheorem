# Track F ES12B and kernel import — accepted checkpoint

Checkpoint date: 2026-10-08. Run: `20261008T172134526952Z` (17:21:34.526952 UTC / 10:21:34.526952 America/Phoenix).

**Status: ES12B and TRACKF_IMPORT accepted.** The supplied user-kernel build, exact foundation audit, receipt and Lake backup have been cross-checked against the reviewed integration package. **Full ES12 remains open at the universal capacity or occupation-gap construction.**

## Accepted baseline

| Item | Recorded value |
| --- | --- |
| Integration package | `5UP_TrackF_Integration_v0_1_0` |
| Cumulative accepted base | `5UP_TrackF_ES12A_v0_12_1` |
| Kernel | `FiberSpace-Oct6_Combined_v2` |
| User kernel path | `/home/js-one/Fork/FiberSpaceCombined` |
| Toolchain | `leanprover/lean4:v4.35.0-rc3` |
| Import gate | `accepted` |
| Exact expected / observed reports | **298 / 298** |
| Parent / new reports | **294 ES12A + 4 ES12B** |
| Approved foundations observed | `propext`, `Classical.choice`, `Quot.sound` |
| Preflight / postflight errors | 0 / 0 |
| Full ES12 | **Open: global construction** |

User evidence directory:

```text
/home/js-one/Downloads/5UP_TrackF_Integration_v0_1_0/build-results/20261008T172134526952Z
```

## Verification results

The import audit contains exactly the 298 declarations in the package manifest, in the same order, with no omissions, extras or duplicates. Its first 294 reports agree with the accepted ES12A build. All four new ES12B reports use only the approved foundations. The complete report list also matches the supplied receipt.

Both stages exited with code 0. Scanning each supplied stage log found zero compiler errors, recovery placeholders, unsafe reports, panics, recursion failures or heartbeat failures. The build log records successful compilation of `TrackF_ES12B_GlobalCapacityBridge` and `FiberSpaceTrackF`, and ends with `Build completed successfully (9369 jobs).` Upstream replay output in the build log is separate from the exact 298-report import audit.

| Stage | Elapsed seconds | Peak aggregate process-group RSS, bytes | Exit | Resource termination |
| --- | ---: | ---: | ---: | --- |
| `lake build FiberSpaceTrackF` | 72.174 | 7,892,279,296 | 0 | None |
| `lake env lean Verification/TrackF/TrackF_ImportAudit.lean` | 7.625 | 7,496,253,440 | 0 | None |

Recorded limits: six CPUs, 8,000,000,000 bytes aggregate RSS, and 14,400 seconds. Recorded CPU affinity: 0–5. Combined stage time: 79.799 seconds.

Verification scope: the uploaded logs, receipt and baseline backup were reviewed locally against the release source bytes. The successful Lean compilation and installed-source postflight are evidenced by the user-kernel run. No additional local Lean compilation or direct read of the remote installed sources was performed during this review.

## Integration and current configuration

The installer reports creation of these four files and their corresponding four additive Lake targets:

```text
TrackF/ExactSpecies/TrackF_ES12A_OwnerDepthCompatibility.lean
TrackF/ExactSpecies/TrackF_ES12B_GlobalCapacityBridge.lean
TrackF/Integration/FiberSpaceTrackF.lean
Verification/TrackF/TrackF_ImportAudit.lean
```

The uploaded `lakefile.toml.before` matches the reviewed kernel baseline byte for byte. Appending the reviewed integration block reproduces the installed configuration hash recorded in the receipt. Parsing the before and expected after configurations confirms that all 389 existing `lean_lib` registrations and all other settings are preserved; the total becomes 393 libraries. The 258 default targets are unchanged.

| Configuration | SHA-256 |
| --- | --- |
| Before import | `36a1e46ec267f69eac008d26e72cf04612b59a15274b39332aec6223d2658b8d` |
| Accepted installed configuration | `26a589007896323cba55d082fd92815af126f831c7a81ddf85b951b2606301b9` |
| Verified toolchain baseline | `fe01b15878e13f2e8ea907e8fa578aa59cca379a189394a60b7048045537f19f` |
| Verified Lake manifest baseline | `f8402d76ff2ca9dbf46eff9a3e37ff1ddcda4c8400148d8f454c0846a602a8fc` |

**Future module installers must account for the accepted installed configuration hash above.** The earlier pre-integration Lake hash remains a historical baseline.

The aggregate entry point imports the existing `FiberSpaceCombined` and the ES12B module. New work can use:

```lean
import FiberSpaceTrackF
```

The installer adds the aggregate entry point; its reviewed installation code does not rewrite the existing `FiberSpaceCombined.lean`.

## What ES12B now establishes

These four new theorems are compiled and audited:

- `occupation_gap_of_baseSafe_capacity`
- `occupation_gap_of_freshTailFirstMoment_lt_baseSafe`
- `goldbach_forall_of_uniform_baseSafe_capacity`
- `goldbach_forall_of_uniform_occupation_gaps`

For a fixed midpoint `M ≥ 3`, a certified lower bound `L` on the base-safe population, an upper bound `U` on the actual fresh-tail population, and `U < L` imply an occupation gap and Goldbach-set nonemptiness. A strict first-moment estimate supplies a sufficient upper bound when that estimate can be proved. The two uniform theorems assemble these conclusions from explicitly supplied certificates for every midpoint.

The universal certificate assumptions remain visible in the theorem statements. ES12A's shared-prime depth laws constrain each realized occupation label; ES12B connects a separately justified global capacity separation to a gap. The next arithmetic construction must force that separation across the actual populations.

## Next proof module: ES12C

Proposed module: `TrackF_ES12C_GlobalCapacityEstimate.lean`.

The direct capacity construction target is:

```lean
∀ M : ℕ, 3 ≤ M → ∃ N L U : ℕ,
  L ≤ (FiveUP.UnitModular.baseSafeSources M N).card ∧
  (FiveUP.UnitModular.freshTailBlocked M N).card ≤ U ∧
  U < L
```

The alternate direct occupation target is:

```lean
∀ M : ℕ, 3 ≤ M → ∃ d : ℕ,
  FiveUP.TrackF.ExactSpecies.NonPPOccupationGap M d
```

ES12C must construct one of these from independently proved arithmetic relations. An assumption supplying the same universal separation would leave this obligation open. Finite runs can guide and test candidate estimates; they do not discharge the universal quantifier.

The planned investigation is an owner-spectrum and reflected-phase relation controlling the actual fresh-tail population while preserving a lower bound on the base-safe population. Keep shared-support and disjoint-support branches explicit, retain equal-depth cancellation, and discharge any cutoff restrictions used by Track C's cube-safe specializations. Use the exact owner partition or certified overlap credits if repeated incidences make a first-moment bound too large. Additional proof subgates may be needed.

| Stage | Current status |
| --- | --- |
| ES12A exact occupation and local depth compatibility | Accepted; successfully imported |
| ES12B capacity bridge and conditional uniform assembly | **Accepted in the user kernel** |
| ES12C universal capacity / occupation-gap construction | Open arithmetic proof obligation |
| Proposed `TrackF_GoldbachClosure` | Assemble after ES12C is proved |

A proved universal ES12C certificate can be passed to the audited ES12B bridge to obtain Goldbach-set nonemptiness for every `M ≥ 3`, covering even targets at least 6. Any final statement including the target 4 also needs its elementary case. Twin Prime closure remains a separate goal.

## Source and evidence provenance

Integration ZIP SHA-256: `863f93e72463ed5c3465d4b72c54d1b2c4f18857456f1423d9c68b50daecb2fd`.

The cumulative ES12A source hash is unchanged from its accepted v0.12.1 build. All four source files match the release manifest hashes and pass the package's source-token policy.

| Reviewed package source | SHA-256 |
| --- | --- |
| `TrackF/ExactSpecies/TrackF_ES12A_OwnerDepthCompatibility.lean` | `46574d092390dc81a9351e619e0d784c31a111dae81aefd965cea043d649d7f4` |
| `TrackF/ExactSpecies/TrackF_ES12B_GlobalCapacityBridge.lean` | `a5b34d056e4fa8b6c43b94ecfde6853151502ec9598a0d86c1be25b7220d22c1` |
| `TrackF/Integration/FiberSpaceTrackF.lean` | `7c02757e8cb1f72829cde0354b07c59f3145523398733ac0467f6e69324ce364` |
| `Verification/TrackF/TrackF_ImportAudit.lean` | `2ad161b1f137658fee71474d2f7cc7ff98a0af8293f4876d2e5486b2360db4c6` |

| Uploaded evidence file | SHA-256 |
| --- | --- |
| `TrackF_import_summary.json` | `9d51a0665c4c7857c654c42120a58e9e3b7914a33c895e83056edf31d94bdcd7` |
| `TrackF_import_build.log` | `d08b0451cec8a5e19faa5e0640dd0de12e540943f5682460bdf0a24c6e7d1df8` |
| `TrackF_import_axioms.log` | `f5a1cddb91464a9f4b80449fe3c2c895ef654e74defe5ef9aba8454d8c9112dc` |
| `lakefile.toml.before` | `36a1e46ec267f69eac008d26e72cf04612b59a15274b39332aec6223d2658b8d` |

This checkpoint records the completed user-kernel run. The original integration ZIP and its preparation-time documentation are retained as historical release artifacts.

# Native 5iBER API alignment audit

Checked against the accepted October 6 `5UP_FiberSpace_Kernel_API_Guide_C4_Fix2_2026-10-06.md` and the Drive `FiberSpace-Oct8_Combined_v3` tree.

| Research operation | Authoritative installed surface | This package's status | Public LeanHPC access |
|---|---|---|---|
| Full quotient/remainder | `FiveUP.UnitModular.qrEncode/qrDecode`; signed `MURHPC.SignedQR.encode` | `signed_qr`: exact Python mirror | Not currently public |
| Wave value, residual | `MURHPC.ShearWave.coordinate/quotient/residual` | `wave_value`, `inverse_phase`: exact Python mirrors for a single modulus | Not currently public |
| Signed Shear transport | `MURHPC.ShearWave.segment_transport` | `shear_transport`: exact Python mirror | Not currently public |
| Complete zero fiber, Ray | `MURHPC.ShearWave.residual_fiber_iff`, `coordinate_ray`, `zero_fiber_cofactor` | `wave_fiber_count/points`: exact Python mirror | Not currently public |
| Exact PrefixMask interval | C3b `MURHPC.FiniteOwnerPrefix.query/segmentCount`; owner-query bridge | `prefix_wave_mask`: independently generated bitset based on individual zero fibers | Not currently public |
| Normalized Track C owner capacity | `FiveUP.UnitModular.TrackC.factorCappedCapacity` and prior Track C sources | `normalized_capacity_native`: independent test implementation; only arithmetic claims | Not currently public |
| Exact source semiprime partition | Track F/Track C arithmetic species / proper owner definitions | `source_population_native`: exact research implementation | Not currently public |
| Physical paired-family point | `API/Lean/MURHPCPythonAPIService.lean` (`paired_family`, `family_point`) | `kernel_api_witness.py`: actual Lean-backed call when run locally | **Yes** |
| Geometric PrimeEX signature | Proposed PrimeEX expansion / cumulative Track F exact species | Optional local classification only; not claimed compiled | Not currently public |

## Acceptance conditions

1. Do not represent the Python mathematical mirrors as actual execution of C3b/C4 through Lean. Local tests validate arithmetic correspondence only.
2. `api.health()['operations']` is authoritative. Do not send unlisted operations to the public service, even if the internal Lean theorem exists.
3. `family_point` supplies arithmetic paired geometry but not first-owner certification: the service reports `ownership_checked=false`.
4. For complete kernel-side `L/U/transfer` comparison, the other ES12C development conversation can publish **read-only, bounded API operations** for `source_prefix_card`, `source_species_counts`, `trackc_stage_cost`, `signed_owner_spectrum`. All must call existing canonical definitions and return exact integer strings, physical window details, equality corrections and stage-resonance flags. Do not implement a parallel proof theory in the service.
5. The API guard should retain receipt validation, Linux/process cap, 6-core limit, and 8-GB RSS/4-hour bounds of the accepted Python client. Do not assume the 12-GB acceptance-harness allowance applies to research clients.
6. No new Lean source or import was created in this testing package; direct `lake env lean --run` is reserved for accepted service entry points.

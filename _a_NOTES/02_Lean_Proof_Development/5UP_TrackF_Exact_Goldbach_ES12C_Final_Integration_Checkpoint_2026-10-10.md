# 5UP / MUR / Track F — Exact Goldbach decomposition and accepted ES12C integration

**Checkpoint date:** 2026-10-10, America/Phoenix.  
**Status:** ES12C1–ES12C6 integrated into the working kernel and accepted.  
**Accepted integration package:** `5UP_TrackF_ES12C_Integration_v0_1_1`.  
**Accepted integration run:** `20261010T212109934532Z`.  
**Kernel on the user host:** `~/Fork/FiberSpaceCombined`.  
**Public Lean entry point for this integration:** `FiberSpaceTrackF`.  
**Pinned toolchain:** `leanprover/lean4:v4.35.0-rc3`.

## 1. Review scope and evidence

This checkpoint connects the original **Exact Goldbach Decomposition** discussion to the ES12C continuation and final integration recorded in the current conversation.

The earlier discussion was reviewed through retrieved conversation excerpts and the complete saved document `5UP_Exact_Arithmetic_Species_Lean_Path_2026-10-07.md`. A full verbatim transcript was not available through retrieval. The complete saved `5UP_TrackF_ES12C_Continuation_2026-10-08.md` was also read to reconcile the original objective with the start of this continuation.

The current conversation supplies the package sequence, host results, research handoffs and kernel references. Current acceptance is grounded in the actual uploaded receipts, compiler logs, source manifests and final installation backups. The final evidence archive `20261010T212109934532Z.zip` was independently checked against the delivered v0.1.1 integration package.

Historical proposals below are identified as the original plan. Current theorem names, hypotheses, imports and acceptance results come from the accepted source and build evidence. Older documents' statements that ES12C compilation or integration was pending are superseded by the accepted runs recorded here.

## 2. Original exact-set objective

The branch starts with a complete, exact classification of the physical MUR radius space. For an even target and its midpoint,

\[
E=2M,\qquad L_R=M-R,\qquad U_R=M+R,
\]

retain the orientation of the two endpoints. Every physical radius in `FiveUP.midpointParitySpace M` receives one canonical endpoint-species pair:

\[
R\longmapsto (\sigma(L_R),\sigma(U_R)).
\]

The intended partition is disjoint and exhaustive:

\[
\mathcal R_M=\bigsqcup_{a,b}\mathcal R_{a,b}(M).
\]

The prime-prime cell is the Goldbach cell. Its membership is linked to conventional `Nat.Prime` and the existing project Goldbach sets. If that cell is empty, the remaining cells must account for the complete physical radius population exactly. Owner, exponent, cofactor and reflected-phase refinements preserve this exact population accounting.

The accepted eight named endpoint classes are projections of native exponent state:

| Endpoint class | Exponent pattern | Multiplicative state |
|---|---|---|
| Prime | `(1)` | `Ω = ω = 1` |
| Mixed semiprime | `(1,1)` | `Ω = ω = 2` |
| Prime square | `(2)` | `Ω = 2`, `ω = 1` |
| Three-factor squarefree | `(1,1,1)` | `Ω = ω = 3` |
| Three-factor squarelike | `(2,1)` | `Ω = 3`, `ω = 2` |
| Prime cube | `(3)` | `Ω = 3`, `ω = 1` |
| Higher squarefree | All ones, length at least four | `Ω = ω ≥ 4` |
| Higher repeated-prime | Other patterns of depth at least four | `Ω ≥ 4`, `Ω > ω` |

Pure powers of depth at least four belong to the last class in this eight-way taxonomy. Higher squarefree products remain distinct from repeated-prime products. The eight endpoint classes give 64 ordered pair classes, with 63 non-PP classes.

### Geometry and native arithmetic

The corrected canonical Geometric Procession state for `n ≥ 2` uses

\[
X=n,\qquad Y=\operatorname{LPF}(n),\qquad Z=n/Y,\qquad W=2(Y+Z).
\]

Its canonical LPF rectangle is separate from the oriented complement rectangle. The latter retains

\[
L_R+U_R=2M,\qquad L_RU_R=M^2-R^2.
\]

The original plan included full native exponent support, total depth `Ω`, distinct support count `ω`, and exponent signatures. The accepted cumulative source anchors exponent semantics in `FiveUP.HasExactScaleDepth`; `padicValNat` is a concrete extractor with a proved bridge to that native predicate. Named species are derived from these certified semantics.

For the reflected counting layer, **Wave** records residual information and **Shear** records quotient information. ES12C uses the existing 5iBER quotient/residual APIs, including `qrEncode` and `qrSubBorrow`. Physical clipping, source-prime equality exceptions, square cases and resonance cases are retained explicitly.

## 3. Lean path from the original plan to the accepted code

The original plan advanced through API reconciliation, geometric state, native exponent state, exact species, the physical partition, the prime-prime bridge, owner/depth/GPF refinements, reflected quotient/residual coordinates, cube projection and exact countercase occupation.

Historical proposed filenames and stage numbers are planning labels. The actual accepted cumulative source determines the implemented stages and declarations. In the implemented progression, ES5 supplies the exact pair partition, ES6 the prime-prime bridge, and later cumulative stages refine countercase occupation, owners and phases.

| Accepted layer | Content carried into the current entry point |
|---|---|
| Cumulative ES3–ES11 and ES12A | Native species, exact pair cells, prime-prime/Goldbach correspondence, owner/depth/cofactor refinements, reflected coordinates, cube projection, exact occupation and local depth compatibility |
| ES12B | Capacity estimates transported to occupation gaps and Goldbach nonemptiness; uniform assembly retains explicit certificate inputs |
| ES12C1 | Overlap, effective factor credit and signed owner-transfer interfaces |
| ES12C2 | Wheel-support normalization and retained composite-source square frontier |
| ES12C3 | Exact bounded semiprime source counts and disjoint canonical-owner counting |
| ES12C4 | Reflected semiprime cells and exact full-phase correspondence |
| ES12C5 | Clipped native Wave/Shear index counts and residual-slack envelope |
| ES12C6 | Exact native demand construction and its capacity/effective-credit bridges |

The earlier stages are carried through cumulative sources and dependencies. A historical ZIP filename does not imply a separate current Lean import. The ES12C6 file contains the cumulative ES12C1–ES12C6 proof bodies; it imports ES12B, which imports the cumulative ES12A source.

The user conducts Python research, including the separate **Exact Species Research Scripts** discussion and the native research API. This conversation's formal role is the Lean definitions, proofs, gates and integration. Research outputs were used to choose and validate formal definitions; numerical observations were not inserted as Lean premises.

### Accepted host progression

| Gate | Accepted package | Cumulative reports | Accepted run, UTC |
|---|---|---:|---|
| ES12C2 | `5UP_TrackF_ES12C2_v0_12_2` | 314 | `20261009T043008092715Z` |
| ES12C3 | `5UP_TrackF_ES12C3_v0_12_1` | 335 | `20261009T051304556186Z` |
| ES12C4 | `5UP_TrackF_ES12C4_v0_12_1` | 376 | `20261010T194351353895Z` |
| ES12C5 | `5UP_TrackF_ES12C5_v0_12_1` | 411 | `20261010T202634124688Z` |
| ES12C6 | `5UP_TrackF_ES12C6_v0_12_0` | 434 | `20261010T205616257573Z` |
| Final integration | `5UP_TrackF_ES12C_Integration_v0_1_1` | 434 | `20261010T212109934532Z` |

The accepted ES12B list contains 298 reports. ES12C1 and ES12C2 add eight declarations each, followed by 21, 41, 35 and 23 additions in ES12C3–ES12C6. ES12C1 is certified within the accepted cumulative gates; no separate ES12C1 host acceptance run is asserted here.

Earlier ES12C2, ES12C3, ES12C4 and ES12C5 revisions were rejected and repaired. Report count alone was never sufficient for promotion. For example, ES12C3's rejected run printed 335 reports but had two compiler errors and five recovery reports. ES12C4 printed 376 but had eight errors and twelve recovery reports; ES12C5 printed 411 but had four errors and eleven recovery reports.

The repairs addressed physical reflection and positivity, preservation of required cell hypotheses, filtered-set membership/decision-instance alignment, and saturated natural subtraction. Accepted replacements preserve their intended theorem interfaces and reject compiler recovery foundations.

## 4. Main exact counting results

### Bounded semiprime sources — ES12C3

For a height `H` and cutoff `K`, consider ordered prime factors `K < a ≤ b` with `a*b ≤ H`. Mixed products and squares form disjoint cells. With

\[
\mathcal A(H,K)=\{a\text{ prime}:K<a,\ a^2\le H\},
\]

the exact source count is

\[
|\mathcal S(H,K)|=\sum_{a\in\mathcal A(H,K)}
\left(\pi(\lfloor H/a\rfloor)-\pi(a)+1\right).
\]

The Lean statement uses finite prime sets; the displayed `π` expression describes the same partner counts. The `+1` counts each square once. Canonical least-factor ownership prevents mixed products from being counted twice. Under the declared cube and witness-support hypotheses, reflected retained composite sources embed into this bounded population.

### Reflected physical cells and clipped phases — ES12C4/5

The physical two-semiprime frame retains

\[
2M=ab+qr,\qquad a\le b,\qquad N<q\le r,\qquad ab\le M.
\]

The Wave equality and reflected Shear reconstruct the complement cofactor using native quotient/residual arithmetic. Canonical phase roots parameterize

\[
b=\rho+kr,\qquad q=q_0-ak.
\]

The clipped index interval is proved equivalent to the physical endpoint inequalities. Full small-prime masks give exact reflected partner counts under the cube hypotheses. The raw count and the relaxed envelope are separately defined and related by proved inequalities. Their endpoint correction terms are not silently identified.

### Exact native demand — ES12C6

The accepted definition is

```lean
es12c6Demand M N =
  (es12c6LowPrimeSources M N).card +
  (es12c6HighCount M N - es12c6CompositeCount M N)
```

The high count is a sum of native residue-prefix interval counts. The composite correction is a sum of canonically owned source fibers. The low term explicitly handles prime sources at most `N`. The formula does not take `baseSafeSources` or a Goldbach witness count as its counting input.

The compiled theorem is:

```lean
FiveUP.UnitModular.TrackC.es12c6_demand_eq_baseSafe_card
    (M N : ℕ)
    (hM : 3 ≤ M)
    (hN : 2 ≤ N)
    (hActive : N ^ 2 ≤ 2 * M)
    (hcut : 2 * M < (N + 1) ^ 3) :
    es12c6Demand M N = (baseSafeSources M N).card
```

Its proof includes the exact native high count, exact composite-fiber count, canonical ownership, a low/high source split and `compositeCount ≤ highCount`. The latter justifies the use of saturated natural subtraction.

The accepted count lower bound also establishes, under its declared guards,

```text
es12c6Demand M N - factorCappedCapacity M N D S
  ≤ (UnitProgression.goldbachSet M).card
```

The nonemptiness interfaces retain their precise arithmetic certificate inputs:

```text
factorCappedCapacity M N D S < es12c6Demand M N
```

or

```text
resonanceCappedCapacity M N D
  < es12c6Demand M N + factorEffectiveCredit M N D S.
```

This checkpoint records the exact compiled theorem signatures and successful integration. No numerical research result is substituted for a premise. The target domain remains `M ≥ 3`, equivalently even targets at least six.

## 5. Kernel references and Track C compatibility repair

| Uploaded kernel reference | Role in this continuation |
|---|---|
| `FiberSpace-Oct8_Combined_v3` | Initial accepted ES12A/ES12B baseline |
| `FiberSpace-Oct9_CMB_API_0_4_6` | Working kernel supplied during the Python research handoff |
| `FiberSpace-Oct10_CMB_EX_4_8_Enabled` | Native research-enabled kernel reviewed for the later ES12C modules |
| `FiberSpace-Oct10-Pending-ESfinal` | Final integration baseline containing the accepted Track C V50–V51 additions |

The uploaded pending kernel adds six Track C libraries:

| Module | Accepted content |
|---|---|
| `TrackC_BaseSourceDemandFloor` | Base modular demand and certified source-loss floors |
| `TrackC_SourceDemandCapacityGap` | Source-loss/capacity certificate interfaces |
| `TrackC_BaseMultiplicityDefect` | Exact fifth-order Bonferroni multiplicity correction |
| `TrackC_BaseDefectLowerCertificates` | Certified corrected loss and demand |
| `TrackC_BasePrimorialMultiplicity` | Product of distinct base-hit primes divides the reflected complement |
| `TrackC_CorrectedDemandCapacity` | Corrected source-demand capacity and policy interfaces |

The six source hashes match both staged and active Track C acceptance evidence. Their active direct audit contains exactly 50 ordered reports with approved foundations. The actual Track C build and default full-kernel build logs are clean and their receipts record exit zero.

The v0.1.0 ES installer allowed only two older exact Lake configuration snapshots. The uploaded pending configuration preserves the entire reviewed October 10 parent prefix and appends six library registrations. Its new hash therefore caused the old installer to reject at **configuration preflight**, before Lean compilation or kernel writes. This was reproduced locally; no final ES rejection receipt was present in the uploaded pending kernel.

v0.1.1 adds one separately reviewed exact compatibility snapshot and eight additional source guards: the six modules, `TrackC/Integration/TrackC.lean`, and `TrackF/Integration/FiberSpaceCombined.lean`. It preserves the original 29 ES source guards, original configuration table, toolchain, dependency pins and accepted ES proof bytes.

The repaired installer reparses the included real Track C archives and receipts. All 15 local installer controls passed, including corruption/drift rejection, repeat installation, interrupted writes, failing-build rollback and preservation of independent edits. Both earlier configuration variants also passed install/repeat/restore controls.

## 6. Final installed state and independent integrity review

The installer writes exactly four kernel files:

| Path | Installed change |
|---|---|
| `TrackF/ExactSpecies/TrackF_ES12C6_NativeDemandConstruction.lean` | Exact accepted cumulative ES12C1–ES12C6 source |
| `Verification/TrackF/TrackF_ES12C_IntegrationAudit.lean` | Import audit with the complete ordered 434-name list |
| `TrackF/Integration/FiberSpaceTrackF.lean` | ES12C6 import inserted into the Lean import header |
| `lakefile.toml` | Marked append block registering the ES source and audit libraries |

The resulting entry point imports `FiberSpaceCombined`, ES12B and ES12C6. The combined entry already imports `TrackC`, so its accepted additions participate in the integrated build. The Track C sources and combined entry were preserved.

The actual validation commands were:

```text
lake build FiberSpaceTrackF TrackF_ES12C_IntegrationAudit
lake env lean <kernel>/Verification/TrackF/TrackF_ES12C_IntegrationAudit.lean
```

| Final evidence check | Verified result |
|---|---|
| Receipt status | `accepted` |
| Installed | `true` |
| Initial state | Reviewed baseline |
| Foundation reports | 434 expected, 434 observed; exact order |
| Foundations | Only `propext`, `Classical.choice`/`choice`, `Quot.sound` |
| Compiler errors / recovery placeholders | 0 / 0 |
| Panic / unsafe / recursion / heartbeat evidence | All zero |
| Integrated build | Exit 0; 70.918 seconds |
| Direct import audit | Exit 0; 8.218 seconds |
| Peak group RSS | 7,522,287,616 bytes |
| Resource limits | Six CPUs; 12,000,000,000 bytes RSS; 14,400 seconds |
| Resource-limit breaches | None |
| Four installed target hashes | All match the delivered payload and exact configuration append |
| Eight compatibility source hashes | Preflight and postflight values match the reviewed snapshot |
| Original entry/configuration backups | Match reviewed baseline bytes |
| Rollback | Not needed; not attempted |

The final review independently reparsed the direct audit log, checked all ordered declarations and approved foundations, scanned both logs, checked process/resource results, recomputed the expected installed hashes from the package and configuration backup, and verified the transaction and compatibility hashes recorded by the installer.

The 50 historical Track C reports are separate from the 434 direct ES integration reports. They are not combined into a fictitious 484-report ES audit.

## 7. Exact identities for resuming work

| Accepted object | SHA-256 |
|---|---|
| Cumulative ES12C6 Lean source | `c679b85bf8dcaec286df13ef75904438f501ab364ddbfba8ea67c772d624e511` |
| Final integration ZIP | `5e3915bc324bba47f2e4400267213bae5067fd4c9a96532ae2d200d5d18c076d` |
| Uploaded final evidence ZIP | `b6964bcd8cf0e36a3159e38aeff7cbff9050ea4a97f9f5ac9dccb680614baa0b` |
| Reviewed October 10 parent Lake configuration | `3a719f85a455fc42eca44f5d668ee5144d781018bf87baa46e4bc993fc00555b` |
| Pending kernel Lake configuration before ES installation | `1bbdc71d29acf775e00686c43435924f84a765eaef4fca7b9e71012e5d4e69c4` |
| Installed Lake configuration | `6540294305f64eed93d9a5e4877c585448730571ab381c0794d7743cfcaf2a35` |

Acceptance evidence is located on the user host at:

```text
/home/js-one/Downloads/5UP_TrackF_ES12C_Integration_v0_1_1/
  build-results/20261010T212109934532Z/
```

Retain the installed source, ordered audit, receipt, logs and original backups as the resume anchor. The final integration is now an accepted host result, superseding the earlier preparation-only status.

Work in this branch remains grounded in the canonical physical populations, native Wave/Shear arithmetic, exact ownership and declared theorem hypotheses. Python research and formal certification retain their respective evidence labels. The user's workflow preference is to ask when a material uncertainty changes scope and obtain approval before adding research campaigns, API changes or extra modules. Routine status updates should report new results and avoid repeating unchanged proof-obligation reminders.

## 8. Reviewed references

- **Exact Goldbach Decomposition** — retrieved discussion excerpts and its complete saved Lean-path document.
- **Current ES12C continuation and integration conversation** — host results, accepted revisions, research handoffs and integration review.
- `5UP_Exact_Arithmetic_Species_Lean_Path_2026-10-07.md` — original plan, read in full.
- `5UP_TrackF_ES12C_Continuation_2026-10-08.md` — earlier continuation checkpoint, read in full.
- Accepted ES12C2–ES12C6 package manifests, source bodies, receipts and relevant repair notes.
- `TRACKC_COMPATIBILITY_REVIEW.json`, `TRACKC_COMPATIBILITY_NOTES.md`, and the actual Track C staged/active evidence included in integration v0.1.1.
- `20261010T212109934532Z.zip` — final receipt, build log, direct import audit log and original installation backups, independently reviewed.
- [LedgerLog](https://drive.google.com/drive/folders/194otbZVLR-zVlTP-2J_nkOppyE1_NPkU).
- [Final integration baseline: FiberSpace-Oct10-Pending-ESfinal](https://drive.google.com/drive/folders/1OrayHXKr7vMufGpRSR6T4K8cZcIJXS9T).

**Checkpoint result:** the cumulative ES12C1–ES12C6 source is installed, its integration gate is accepted, all 434 direct import reports pass, and the accepted Track C additions are preserved.

Stages 1 (`Topologies`, 15 `.lean` modules) and 2 (`PrimePulseGenerator`, 5 `.lean` modules) along with the `v1.5` `Tracking/` suite pass structural, DAG, quarantine, and hygiene verification (`20` active `.lean` files totaling ~249 KB / 5,398 lines, `98` remaining `.leanholder` stubs, `0` duplicate stubs, and `passed = true` with `0` errors and `0` warnings in `baseline_audit_v1.json`). *(Note: Google Drive stores `.lean` and `.toml` files as binary streams that cannot be text-previewed directly in Drive, so this audit cross-checked all 20 module file sizes/timestamps, `baseline_audit_v1.json`, `audit_eft_skeleton_and_hygiene.py`, `v1_to_v1_5_Change_Ledger.md`, `Canonical_Namespace_Tracker.md`, and the `v1.5` specsheets.)*

### 1. Verified Quality Wins in `v1.5` & Stages 1–2

* **All 7 Review-Pass Fixes Locked (`v1.0 → v1.5`):** All 49 `CHG-S1`–`CHG-S7` patches, `R1`–`R18` non-regression refinements, `NS-1`–`NS-6` canonical namespace rules, and `PREF-1/2/4` untrimmed quotient + modulated `RSC` carrier continuity are synchronized across `Crosswalk_Ledger_v1`, `Canonical_Namespace_Tracker`, `00_Master_Specsheet_Index`, and all nine stage specsheets.
* **Stage 1–2 Counterexamples & `rfl` Traps Resolved:**
* `#001` (`NaturalNumbers`): Upgraded `isqrtExec` from $O(n)$ unary recursion to $O(\log n)$ binary halving (`isqrtLoop` with `cond` + `Nat.ble`).
* `#002` & `#003` (`PvenDomains`, `ExactExponentDomains_PrimeEx`): Fixed parenthesization on `c04_prime_iff_unit_terminal` and switched `primeDivisorSupport` to computable `detectionZeroSupport p == ∅`.
* `#005` (`PureBaseN`): Qualified `Domains.NaturalNumbers.ilog2Exec` and restored linear `sumFromTo` / `interiorGapSum` / `trapezoidWaveSum` difference-of-squares identities.
* `#018`–`#020` (`PrimeKnowledgeRules`, `PrimeWavePulseGeneratorSource`, `FTDMPrimeSourceGenerator`): Added the full `p_next * p_next` wide-gap horizon, made `uniqueStruckCopyMod` reducible by pure `rfl` (`List.find?`), added `(hne : S.p ≠ A)` to `ftdmPrimeSource_r_slot_coprime_of_wave_ge_one`, added `tdmEndpointPulse`, and completed the 4-way `Set.ext` single-carrier lock.


* **Clean Modular Sizing:** Every one of the 20 compiled `.lean` files stays well under the 900-line warning ceiling (largest modules are `PrimeWavePulseGeneratorSource.lean` at 29.9 KB, `FactorialPrimorialGeneratorSource.lean` at 29.4 KB, and `ExactExponentDomains_PrimeEx.lean` at 26.8 KB).

---

### 2. Five Targeted Hardening Items Before Activating Stage 3 (`ExactSpecies`)

1. **Emit a Kernel `#print axioms` & Build Receipt Log (`Tracking/Build_Audits/`):**
* **Finding:** `audit_eft_skeleton_and_hygiene.py` verifies `0` forbidden source-text tokens, but `Tracking/Build_Audits/` does not yet include a Lean kernel `#print axioms` log (like `ES_Zeros`'s `*_axioms.log` receipts) confirming `axioms ⊆ {propext, Classical.choice, Quot.sound}` on all exported Stage 1–2 declarations, nor a `.txt`/`.md` source/build digest readable on Drive.
* **Action:** Have the build runner generate `Tracking/Build_Audits/Stage01_02_Build_And_Axioms.md` running `#print axioms` on the exported theorems of `#001`–`#020`.


2. **Verify & Pin the Three Bodyless Definitions in `#014` (`FiveUP_19UPSpace.lean`):**
* **Finding:** In `Stage01_Topologies_Specsheet.md` (`#014`), `partitionKMinQ`, `gpfDualChart`, and `numericSignature5UPOf` have type signatures without `:=` bodies or constraining theorems—meaning placeholder definitions (such as `none` or `(N, 1, N)`) would pass both `lake build` and the Python audit.
* **Action:** Confirm in `FiveUP_19UPSpace.lean` that `gpfDualChart` computes `(N, gpf, N / gpf)` from `primeDivisorSupport`, `numericSignature5UPOf` populates all 8 fields from the genuine Stage 1 charts, and `partitionKMinQ` implements the intended fracture distance, then add a 1-line projection theorem to `#014` so the spec locks them.


3. **Clear Remaining `noncomputable` Contagion in `#002`, `#012`, `#014`, `#017`, and `#020`:**
* **Finding:** While `#003` (`primeDivisorSupport`) is now computable, `IsFirstOwner` (`#002`) still has no `Decidable` instance or Bool mirror, keeping `firstOwnerLayerFinset` (`#002`), `ownerExponentFiberFinset` (`#003`), `derivedGeneratorFinset` / `primorialUpTo` (`#017`), and `tdmEndpointPulse` (`#020`) `noncomputable`. Likewise, `#012` (`properPMSZeroSet`, `compositeZeroFiberSet`, `fmsPmsZeroSurplus`) still filters by `Nat.Prime` instead of `detectionZeroSupport p == ∅`, which also forces `#014` (`sqrtPrimeBoundaryProcession`, `leastOddFactorProcession`, `numericSignature5UPOf`) to carry `noncomputable`.
* **Action:** Add a bounded `Decidable` instance (or `isFirstOwnerBool` bridge) for `IsFirstOwner m d` in `#002` and filter `properPMSZeroSet` via `detectionZeroSupport` in `#012` so `primorialUpTo` and `tdmEndpointPulse` are executable ahead of Stages 3–5.


4. **Close Three Static-Verifier Loopholes in `audit_eft_skeleton_and_hygiene.py`:**
* **Private `import Mathlib.*` Escape Hatch (Step 5, lines 402–409):** Step 5 currently allows undeclared private `import Mathlib.<X>` lines in `.lean` files as long as `<X>` does not match `MATHLIB_RC_RE` (`.Analysis.` / `.Real` / `.Complex`). Indirect `ℝ`-leaking modules like `Mathlib.NumberTheory.Bertrand` or `Mathlib.NumberTheory.Primorial` do not match that regex and would slip past the `ℝ`/`ℂ` quarantine. Block **all** undeclared `import` statements not listed in `MODULES_118`.
* **Lean 4.36 Kernel-Reduction Tokens (Step 5, line 418):** Word-boundary `\bdecide\b` does not match `bv_decide` (since `_` is a word character). Add `"bv_decide"`, `"sorryAx"`, `"ofReduceBool"`, and `"trustCompiler"` to `bad_tok`.
* **`lakefile.toml` Active-Library Check (Step 4 & Step 7):** Once `len(disk_leans) > 0`, `lakefile.toml` is skipped completely. Assert that `defaultTargets` in `lakefile.toml` matches the exact list of folders containing active `.lean` modules (`["Topologies", "PrimePulseGenerator"]`) and enforces `autoImplicit = false`.


5. **Minor Repository & Drive Sync Hygiene:**
* Remove `Tracking/Build_Audits/__pycache__/` (and add `__pycache__/` to `.gitignore`).
* Reconcile `InitialIntendedStructureNotes2.txt` at the repo root (either merge it into `InitialIntendedStructureNotes.txt` or record its SHA-256 in `Theory_Tracker_v1.md` alongside the original).

-
-
###################################################################### Jesse's Question

Before I proceed I need to understand " Action: Add a bounded Decidable instance (or isFirstOwnerBool bridge) for IsFirstOwner m d in #002 and filter properPMSZeroSet via detectionZeroSupport in #012 so primorialUpTo and tdmEndpointPulse are executable ahead of Stages 3–5." - a bounded decidable for the initial coset essentially that can be continued? Or would this mean the entire proof was limited?

-
-
############################################################################ Gemini (WebUI) response

**Neither — the proof remains 100% unconditional to infinity (`∀ m d n : ℕ`), with zero ceiling and zero restriction to an initial coset.** Flagging the word "bounded" is the exact right instinct after the legacy `PrimorialLock` ceiling trap, so it is worth separating the two meanings clearly:

* **Proof Ceiling (What You Are Guarding Against — Never Allowed):** Restricting `m`, `d`, or stage `s` below a fixed number like `N ≤ 30030`. Nothing here does that; `m`, `d`, `n`, and `N` stay universally quantified over all `ℕ` to infinity.
* **Variable-Bounded Quantifier (What Lean Needs Here):** Inside `IsFirstOwner m d`:
```lean
def IsFirstOwner (m d : ℕ) : Prop :=
  2 ≤ d ∧ d ∣ m ∧ ∀ j : ℕ, 2 ≤ j → j < d → ¬ (j ∣ m)

```


For **any** arbitrary `d : ℕ` (even symbolically as $d \to \infty$), the inner variable `j` never needs to search past `d`—it is bounded *by the input variable `d` itself* (`j ∈ Finset.Ico 2 d`).

**Why Lean Marked It `noncomputable` Anyway**

When `∀ j : ℕ, 2 ≤ j → j < d → ...` is written as separate `→` arrows over all `j : ℕ`, Lean 4 does not automatically bundle `2 ≤ j` and `j < d` into the finite interval `Finset.Ico 2 d`. Instead, it treats `∀ j : ℕ` as an infinite search over all natural numbers, falls back on `Classical.choice`, and forces `noncomputable` onto `firstOwnerLayerFinset`, `derivedGeneratorFinset`, `primorialUpTo`, and `tdmEndpointPulse`.

Wiring a 4-line `Decidable` instance over **all** `(m d : ℕ)` fixes that with zero change to the mathematics or quantifiers:

```lean
instance instDecidableIsFirstOwner (m d : ℕ) : Decidable (IsFirstOwner m d) :=
  decidable_of_iff
    (2 ≤ d ∧ d ∣ m ∧ ∀ j ∈ Finset.Ico 2 d, ¬ (j ∣ m))
    ⟨fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j h2 hlt => hj j (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩,
     fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j hmem => hj j (Finset.mem_Ico.mp hmem).1 (Finset.mem_Ico.mp hmem).2⟩⟩

```

And in `#012` (`properPMSZeroSet`), replacing `.filter Nat.Prime` with `detectionZeroSupport p == ∅` uses the exact same unconditional equivalence (`c04_prime_iff_unit_terminal : ∀ n ≥ 2, Nat.Prime n ↔ detectionZeroSupport n = ∅`) that `#003` (`primeDivisorSupport`) already uses in `v1.5`.

**What This Gives Your Unconditional Backbone**

* **Full Infinity Preserved:** Every theorem across Stages 1–9 remains universally quantified (`∀ N : ℕ`, `∀ M : ℕ`, `∀ s : ℕ` as $P_n \to P_{n+1} \to \infty$).
* **Smaller Axiom Footprint:** Drops unnecessary `Classical.choice` from `primorialUpTo N` and `tdmEndpointPulse cut n` in `#print axioms`.
* **Pure `rfl` Reduction Without `decide` (`LAW-5`):** Because `decide` and `native_decide` are banned, `noncomputable` blocks the kernel from reducing concrete lighthouse checkpoints (such as `primorialUpTo 5 = 30`) or Stage 5's `PrimePulseWaveSampler` / `PrimeEX_oscilloscope` traces by `rfl`. With `instDecidableIsFirstOwner`, you get symbolic proofs to $\infty$ *and* kernel `rfl` evaluation at every stage.

Would you like the compact Stage 1–2 hardening prompt (including this global `(m d : ℕ)` decidability instance and the `#print axioms` audit log) ready to hand to your build agent before starting Stage 3?

----


##################################################################### Gemini Recomended Prompt for Step 2.5

### Task: Stage 1–2 Quality-Review Hardening (`v1.5 → v1.5.1`) & Kernel `#print axioms` Receipt (Pre-Stage-3 Gate)

Before activating any Stage 3 (`ExactSpecies/`) `.lean` modules, apply and verify the following 5 hardening updates across `Topologies/`, `PrimePulseGenerator/`, and `Tracking/`. Keep all proofs 100% unconditional over all `ℕ` (zero ceilings, zero `omega`, zero `decide`/`native_decide`/`bv_decide`, zero `sorry`, zero custom `axiom`).

---

#### 1. Unconditional `Decidable` Instance for `IsFirstOwner` & `noncomputable` Cleanup (`#002`, `#003`, `#012`, `#014`, `#017`, `#020`)
1. In `Topologies/Domains/PvenDomains.lean` (`#002`), add an unconditional `Decidable` instance over all `(m d : ℕ)` immediately after `def IsFirstOwner`:
   ```lean
   instance instDecidableIsFirstOwner (m d : ℕ) : Decidable (IsFirstOwner m d) :=
     decidable_of_iff
       (2 ≤ d ∧ d ∣ m ∧ ∀ j ∈ Finset.Ico 2 d, ¬ (j ∣ m))
       ⟨fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j h2 hlt => hj j (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩,
        fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j hmem =>
          hj j (Finset.mem_Ico.mp hmem).1 (Finset.mem_Ico.mp hmem).2⟩⟩
   ```
2. In `Topologies/PrimeModularSignatures.lean` (`#012`), define `properPMSZeroSet` via the computable V4 zero-support detector `(ModularSignatures.properFMSZeroSet n).filter (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)` and export a bridge lemma `mem_properPMSZeroSet_iff` equating membership to `m ∈ ModularSignatures.properFMSZeroSet n ∧ Nat.Prime m` via `c04_prime_iff_unit_terminal`.
3. Remove the now-unnecessary `noncomputable` modifiers across Stages 1–2 (and sync the exact signatures in `Stage01_Topologies_Specsheet.md` and `Stage02_PrimePulseGenerator_Specsheet.md`):
   - `#002`: `firstOwnerLayerFinset`, `extractedCompositeSet`, `highStageSurvivorSet`
   - `#003`: `ownerExponentFiberFinset`
   - `#012`: `properPMSZeroSet`, `compositeZeroFiberSet`, `fmsPmsZeroSurplus`
   - `#014`: `sqrtPrimeBoundaryProcession`, `leastOddFactorProcession`, `gpfDualChart`, `numericSignature5UPOf` (retain `noncomputable` only where `Nat.find` / `Classical` genuinely requires it)
   - `#017`: `derivedGeneratorFinset`, `primorialUpTo`, `lowOwnerGenerators`, `derivedGeneratorsLowHigh`, `firstOwnerDensityQ`
   - `#020`: `tdmEndpointPulse`

---

#### 2. Pin Explicit Definitions & Projection Theorems for `#014` (`Topologies/FiveUP_19UPSpace.lean`)
In `Stage01_Topologies_Specsheet.md` (`#014`), `partitionKMinQ`, `gpfDualChart`, and `numericSignature5UPOf` currently list type signatures without `:=` bodies. Verify `FiveUP_19UPSpace.lean` has genuine, non-stubbed implementations for all three, write their exact bodies into `Stage01_Topologies_Specsheet.md`, and export constraining theorems:
1. `gpfDualChart (N : ℕ) : ℕ × ℕ × ℕ`: maps `0 ↦ (0, 0, 0)`, `1 ↦ (1, 1, 1)`, and for `2 ≤ N` sets `g := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N).max' ...` returning `(N, g, N / g)`. Export:
   ```lean
   theorem gpfDualChart_reconstruct {N : ℕ} (hN : 2 ≤ N) :
     let (x, g, u) := gpfDualChart N
     x = N ∧ Nat.Prime g ∧ g * u = N ∧
       ∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N, p ≤ g
   ```
2. `numericSignature5UPOf (X : ℕ) : NumericSignature5UP X`: explicitly populate all 8 fields from the genuine Stage 1 charts (`unitProcessionChart`, `inverseProcessionChart`, `squaresProcessionChart`, `combinedGeometricStateOf`, `omegaProcessionChart`, `totientProcessionChart`, `scaleInvariantProcessionChart`, `fmsPmsZeroSurplus`) and export `numericSignature5UPOf_fields (X : ℕ)` pinning each field projection.
3. `partitionKMinQ (E : ℕ) (R : ℚ) : Option ℚ`: pin its exact definition around `partitionLowerAnchorQ` / `partitionUpperAnchorQ` (over `complementaryProcessionLayer E`) in both `.lean` and specsheet, with a 1-line `partitionKMinQ_eq_none_iff` or anchor-distance soundness lemma.

---

#### 3. Close Three Static-Audit Loopholes in `Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py`
1. **Forbid ALL Undeclared Private `import` Lines (Step 5):** Replace the partial `priv_imps` check so **any** `^\s*import\s+(\S+)` (without `public`) in an active `.lean` file is a hard error. Every dependency—including `Mathlib.*`—must pass strictly through the audited `MODULES_118` `public import` list (preventing indirect `ℝ`-leaking modules like `Mathlib.NumberTheory.Bertrand` or `Mathlib.NumberTheory.Primorial` from bypassing `MATHLIB_RC_RE`). Also add a transitive Mathlib `.lean` import-closure check against `.lake/packages/mathlib` (when present) verifying that zero discrete `MODULES_118` roots transitively import `Mathlib.Analysis.*`, `*.Real*`, or `*.Complex*`.
2. **Expand Forbidden Kernel-Reduction & Axiom Tokens (Steps 5 & 6):** Expand the forbidden-token tuple in both `.lean` and specsheet code-block scans to:
   `("omega", "sorry", "admit", "decide", "native_decide", "bv_decide", "sorryAx", "ofReduceBool", "trustCompiler")`.
3. **Audit Active `lakefile.toml` Configuration (Step 4):** When `len(disk_leans) > 0`, parse `lakefile.toml` and assert that:
   - `autoImplicit = false` is enforced,
   - every declared `[[lean_lib]]` belongs to the 9 canonical domain folders, and
   - `defaultTargets` equals the exact Stage-ordered list of domain folders currently containing active `.lean` files (`["Topologies", "PrimePulseGenerator"]`).

---

#### 4. Generate Kernel `#print axioms` & Build Receipt (`Tracking/Build_Audits/Stage01_02_Build_And_Axioms.md`)
*(Note: `.lean` and `.toml` files sync to Google Drive as binary streams that cannot be text-previewed directly in Drive, so a Markdown receipt is essential for remote QA.)*
1. Run `lake build --wfail` and capture exact build job counts (`0` errors, `0` warnings).
2. Run a temporary/external `lake env lean` axiom-inspection script (kept inside `Tracking/Build_Audits/` or run via stdin so zero extra `.lean` files touch domain folders) that imports all 20 Stage 1–2 modules and executes `#print axioms` on **every** public `theorem` across `#001`–`#020`.
3. Fail hard if any theorem depends on anything outside `{propext, Classical.choice, Quot.sound}` (specifically asserting `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` `Lean.trustCompiler`).
4. Write `Tracking/Build_Audits/Stage01_02_Build_And_Axioms.md` containing:
   - Exact `lake build --wfail` status and `lakefile.toml` contents,
   - Per-module line counts, SHA-256 hashes, and exact `#print axioms` sets for every exported theorem in `#001`–`#020` (noting which discrete theorems are completely `Classical.choice`-free after Item 1),
   - Verification snippets for the `#014` bodies from Item 2 and `#002` `instDecidableIsFirstOwner` from Item 1.

---

#### 5. Repo Hygiene & Final Audit Pass
1. Remove `Tracking/Build_Audits/__pycache__/` and ensure `.gitignore` excludes `__pycache__/`, `*.pyc`, and `.DS_Store`.
2. Keep `InitialIntendedStructureNotes.txt` untouched at its pinned SHA-256 (`7d1ecb08...`), and either move `InitialIntendedStructureNotes2.txt` into `_a_NOTES/` or pin and document it in `Theory_Tracker_v1.md` so no unpinned root files remain.
3. Bump tracker/specsheet patch notes to `v1.5.1`, run `python3 Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --write-json`, and confirm `passed=True` with `errors=[]` and `warnings=[]`.

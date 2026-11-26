"""Narrow verification of the grouped-veto residue-window bridge."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = "MURClosure.GroupedVetoClock"
SOURCE = BASE / "MURClosure/GroupedVetoClock.lean"
VERIFY = BASE / "Verification"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("prior_verifier", BASE / "delivery_support/verify.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
source_text = SOURCE.read_text()
clean = v.strip_comments_and_strings(source_text)
forbidden = v.FORBIDDEN_TOKENS | {"omega", "bv_decide", "sorryAx", "ofReduceBool", "trustCompiler"}
hits = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", clean)) & forbidden)
assert not hits, hits
assert "set_option autoImplicit false" in clean
assert not re.search(r"set_option\s+(?:maxRecDepth|maxHeartbeats)", clean)
names = re.findall(r"^theorem\s+(\w+)", clean, re.M)
definitions = re.findall(r"^def\s+(\w+)", clean, re.M)
helpers = re.findall(r"^private theorem\s+(\w+)", clean, re.M)
assert len(names) == 10

audit = VERIFY / "GroupedVetoClockAudit.lean"
audit.write_text("import " + MODULE + "\n\n" + "\n".join(
    "#print axioms FiveUP.MUR.ReciprocalCofactor." + n for n in names) + "\n")
env = dict(os.environ)
env["LEAN_PATH"] = str(BASE / "native_kernel")
runner = [sys.executable, str(BASE / "runtime/run_lean.py")]
commands = [
    ("compile", runner + [str(SOURCE), "-o", str(SOURCE.with_suffix(".olean")), "-DwarningAsError=true"]),
    ("axioms", runner + [str(audit), "-DwarningAsError=true"]),
    ("kernel", runner + ["leanchecker", "-v", MODULE]),
]
results = {}
for phase, command in commands:
    log = VERIFY / ("GroupedVetoClock_" + phase + ".log")
    result = subprocess.run(command, cwd=BASE, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {"exit_code": result.returncode, "log": str(log.relative_to(BASE)),
                      "log_sha256": digest(log)}
    print(json.dumps({"phase": phase, **results[phase]}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)

axiom_log = (BASE / results["axioms"]["log"]).read_text()
audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_log, re.S)
assert len(audited) == len(names), (len(audited), len(names))
axiom_map = {name: [s.strip() for s in raw.split(",") if s.strip()] for name, raw in audited}
assert set(axiom_map) == {"FiveUP.MUR.ReciprocalCofactor." + n for n in names}
dependencies = {a for values in axiom_map.values() for a in values}
assert dependencies <= v.ALLOWED_AXIOMS, dependencies

prior_sources = json.loads((VERIFY / "ShortWindowCreditSources.json").read_text())
native_source = next(row for row in prior_sources["native_sources"]
                     if row["module"] == "PrimePulseGenerator.FactorialPrimorialGeneratorSource")
assert digest(BASE / native_source["path"]) == native_source["sha256"]
native_manifest = BASE / "native_kernel/source_manifest.json"
assert digest(native_manifest) == prior_sources["native_source_manifest_sha256"]
dep_stems = ["VetoOwnerLedger", "ShortCreditPairClock", "ShortWindowCredit", "AnchoredCosetBisection"]
local_deps = [{"module": "MURClosure." + stem, "path": "MURClosure/" + stem + ".lean",
               "sha256": digest(BASE / ("MURClosure/" + stem + ".lean"))} for stem in dep_stems]
pair_receipt = json.loads((VERIFY / "ShortCreditPairClockVerification.json").read_text())
assert local_deps[1]["sha256"] == pair_receipt["source_sha256"]
short_receipt = json.loads((VERIFY / "ShortWindowCreditAudit.json").read_text())
assert local_deps[2]["sha256"] == short_receipt["source_sha256"]
prior_hashes = {row["path"]: row["sha256"] for row in prior_sources["local_dependencies"]}
assert local_deps[3]["sha256"] == prior_hashes[local_deps[3]["path"]]
mathlib_source = BASE / "runtime/mathlib4/Mathlib/Data/Nat/GCD/BigOperators.lean"
provenance = {
    "new_module": MODULE, "source_sha256": digest(SOURCE),
    "native_source_manifest": str(native_manifest.relative_to(BASE)),
    "native_source_manifest_sha256": digest(native_manifest),
    "native_sources": [native_source], "local_dependencies": local_deps,
    "pinned_mathlib_sources": [{
        "path": str(mathlib_source.relative_to(BASE)), "sha256": digest(mathlib_source),
        "reused_declarations": ["Nat.coprime_prod_right_iff"]
    }],
    "local_public_apis_reused": [
        "shortBlockSources", "shortBlockRaw", "shortBlockVeto", "shortBlockLowerBound",
        "shortCreditRaw_eq_residueWindow", "shortCreditRaw_pair_eq_residueWindow",
        "shortCreditPairClipLength", "residueWindow_intersection",
        "card_residueWindow_quotient_remainder"
    ],
    "native_source_mutations": False, "other_local_source_mutations": False,
    "new_source_status": "warningAsError compiled; all public declarations audited; independently kernel-replayed",
}
provenance_path = VERIFY / "GroupedVetoClockSources.json"
provenance_path.write_text(json.dumps(provenance, indent=2) + "\n")

receipt = {
    "module": MODULE, "source_sha256": digest(SOURCE),
    "public_theorem_count": len(names), "theorems": names,
    "public_definition_count": len(definitions), "definitions": definitions,
    "private_helper_theorem_count": len(helpers), "private_helpers": helpers,
    "source_lines": len(source_text.splitlines()),
    "warningAsError": True, "verification": results,
    "audit_source": str(audit.relative_to(BASE)), "audit_source_sha256": digest(audit),
    "axiom_audit": axiom_map, "axioms": sorted(dependencies), "all_public_theorems_audited": True,
    "new_source_forbidden_identifiers": hits, "resource_overrides": [], "autoImplicit": False,
    "native_sources_modified": False, "other_local_sources_modified": False,
    "source_provenance": str(provenance_path.relative_to(BASE)),
    "source_provenance_sha256": digest(provenance_path),
    "scope_notes": [
        "The wheel multiplies only actual prime veto sources in shortCreditVetoSources intersect the chosen finite block.",
        "Avoiding all selected prime vetoes is exactly coprimality to the wheel; the empty wheel equals one and is positive.",
        "Grouped raw and remaining-veto carriers are exact joint residue windows retaining lowerCofactor L p and properCreditClipLength E L U p ell.",
        "Each grouped count is complete periods plus the entire original-phase remainder window, including intervals shorter than one period.",
        "The grouped lower bound is exactly raw-window cardinality minus the sum of remaining-veto-window cardinalities, using natural subtraction.",
        "Grouped raw-pair intersections allow independent blocks B,C and use the product of the union of their actual source sets, so shared primes are included once.",
        "Pair formulas retain both proper square bounds through shortCreditPairClipLength. The raw-pair hypotheses require prime p,ell,t, p distinct from each source, and both square onsets active.",
        "The selected wheel can grow with the chosen block; no block-independent small-period upper bound is asserted.",
        "No source independence, full-period density replacement, numerical implementation certification, rank cutoff, or universal positive margin is asserted."
    ],
}
receipt_path = VERIFY / "GroupedVetoClockVerification.json"
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"module": MODULE, "source_sha256": receipt["source_sha256"],
                  "public_theorem_count": len(names), "axioms": sorted(dependencies),
                  "receipt_sha256": digest(receipt_path), "status": "passed"}))

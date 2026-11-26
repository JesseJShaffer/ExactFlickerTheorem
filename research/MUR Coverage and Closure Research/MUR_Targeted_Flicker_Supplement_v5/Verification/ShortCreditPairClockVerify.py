"""Narrow verification of the new physical raw-pair clock bridge."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = "MURClosure.ShortCreditPairClock"
SOURCE = BASE / "MURClosure/ShortCreditPairClock.lean"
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
assert len(names) == 9

audit = VERIFY / "ShortCreditPairClockAudit.lean"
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
    log = VERIFY / ("ShortCreditPairClock_" + phase + ".log")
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
native_clock = next(row for row in prior_sources["native_sources"]
                    if row["module"] == "FlickerWaveform.PrimeFlicker_Definitions")
assert digest(BASE / native_clock["path"]) == native_clock["sha256"]
manifest = BASE / "native_kernel/source_manifest.json"
assert digest(manifest) == prior_sources["native_source_manifest_sha256"]
local_deps = []
for stem in ["ShortWindowCredit", "ProperCreditClock", "AnchoredCosetBisection", "SixFamilyCollision"]:
    path = BASE / ("MURClosure/" + stem + ".lean")
    local_deps.append({"module": "MURClosure." + stem,
                       "path": str(path.relative_to(BASE)), "sha256": digest(path)})
prior_receipt = json.loads((VERIFY / "ShortWindowCreditAudit.json").read_text())
assert local_deps[0]["sha256"] == prior_receipt["source_sha256"]
prior_hashes = {row["path"]: row["sha256"] for row in prior_sources["local_dependencies"]}
assert all(row["sha256"] == prior_hashes[row["path"]] for row in local_deps[1:])
provenance = {
    "new_module": MODULE, "source_sha256": digest(SOURCE),
    "native_source_manifest": str(manifest.relative_to(BASE)),
    "native_source_manifest_sha256": digest(manifest),
    "native_sources": [native_clock], "local_dependencies": local_deps,
    "local_public_apis_reused": [
        "shortCreditRaw_eq_residueWindow", "properCreditClipLength", "properCreditPhase",
        "card_residueWindow_quotient_remainder", "jointResiduePattern", "mem_residueWindow",
        "prime_owner_coprime_six"
    ],
    "native_source_mutations": False, "frozen_local_source_mutations": False,
    "new_source_status": "warningAsError compiled; all public declarations audited; independently kernel-replayed",
    "diagnostic_relation": "Proves the physical raw-pair intersection identity and its exact small-period count. Does not certify execution of the earlier Python CRT implementation.",
}
provenance_path = VERIFY / "ShortCreditPairClockSources.json"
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
    "native_sources_modified": False, "frozen_local_sources_modified": False,
    "source_provenance": str(provenance_path.relative_to(BASE)),
    "source_provenance_sha256": digest(provenance_path),
    "scope_notes": [
        "The actual pair carrier is shortCreditRaw(E,L,U,p,ell) intersect shortCreditRaw(E,L,U,p,t).",
        "The common start is lowerCofactor L p. The common upper cofactor is min(U/p,(E-ell^2)/p,(E-t^2)/p), with natural truncated inclusive length.",
        "The canonical joint pattern has D=lcm(lcm(12,ell),t), preserves the collision mask, and imposes both native reflected phases.",
        "The active-window identity requires prime p, ell, t with p distinct from each reflected source; ell and t may coincide.",
        "For t<=ell, only ell^2<=E is needed and the common clip is the existing ell clip.",
        "Distinct primes ell,t>=5 give D=12*ell*t. The period-plus-tail formula retains the original starting phase.",
        "Inactive raw sources and nonresonant source-equals-outer-prime rows are proved empty separately.",
        "No source independence, full-period density substitution, cofactor-rank cutoff, or universal positive margin is asserted.",
        "The theorem closes the physical pair-carrier to residue-window gap; the earlier Python CRT implementation remains separately checked finite numerical evidence."
    ],
}
receipt_path = VERIFY / "ShortCreditPairClockVerification.json"
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"module": MODULE, "source_sha256": receipt["source_sha256"],
                  "public_theorem_count": len(names), "axioms": sorted(dependencies),
                  "receipt_sha256": digest(receipt_path), "status": "passed"}))

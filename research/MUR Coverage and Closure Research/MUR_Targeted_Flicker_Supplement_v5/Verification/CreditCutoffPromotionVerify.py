"""Verify the native contiguous-credit cutoff and least-factor admission bridge."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = "MURClosure.CreditCutoffPromotion"
SOURCE = BASE / "MURClosure/CreditCutoffPromotion.lean"
VERIFY = BASE / "Verification"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


growth_receipt_path = VERIFY / "CreditBankGrowthVerification.json"
growth_receipt = json.loads(growth_receipt_path.read_text())
growth_path = BASE / "MURClosure/CreditBankGrowth.lean"
growth_hash = digest(growth_path)
assert growth_hash == growth_receipt["source_sha256"], "CreditBankGrowth receipt is stale"
assert all(r["exit_code"] == 0 for r in growth_receipt["verification"].values())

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
assert len(names) == 6
assert not re.findall(r"^(?:private\s+)?(?:def|axiom)\s", clean, re.M)

audit = VERIFY / "CreditCutoffPromotionAudit.lean"
audit.write_text("import " + MODULE + "\n\n" + "\n".join(
    "#print axioms FiveUP.MUR.ReciprocalCofactor." + name for name in names) + "\n")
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
    log = VERIFY / ("CreditCutoffPromotion_" + phase + ".log")
    result = subprocess.run(command, cwd=BASE, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {"exit_code": result.returncode, "log": str(log.relative_to(BASE)),
                      "log_sha256": digest(log)}
    print(json.dumps({"phase": phase, **results[phase]}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)

assert digest(growth_path) == growth_hash, "CreditBankGrowth changed during verification"
axiom_log = (BASE / results["axioms"]["log"]).read_text()
audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_log, re.S)
assert len(audited) == len(names), (len(audited), len(names))
axiom_map = {name: [s.strip() for s in raw.split(",") if s.strip()] for name, raw in audited}
assert set(axiom_map) == {"FiveUP.MUR.ReciprocalCofactor." + name for name in names}
dependencies = {a for values in axiom_map.values() for a in values}
assert dependencies <= v.ALLOWED_AXIOMS, dependencies

pn_receipt = json.loads((VERIFY / "PnPlusOneApplicabilityAudit.json").read_text())
pn_source = next(row for row in pn_receipt["sources"]
                 if row["module"] == "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution")
short_sources = json.loads((VERIFY / "ShortWindowCreditSources.json").read_text())
generator = next(row for row in short_sources["native_sources"]
                 if row["module"] == "PrimePulseGenerator.FactorialPrimorialGeneratorSource")
native_sources = [
    {"module": pn_source["module"], "path": pn_source["source_path"],
     "sha256": pn_source["source_sha256"], "provider_file_id": pn_source["provider_file_id"],
     "provider_url": pn_source["provider_url"],
     "reused_declarations": ["PnPlusOneEvolutionStep", "PnPlusOneEvolutionStep.h_lt",
                              "PnPlusOneEvolutionStep.h_adj", "PnPlusOneEvolutionStep.hp_after"]},
    {"module": generator["module"], "path": generator["path"], "sha256": generator["sha256"],
     "provider_file_id": generator["provider_file_id"], "provider_url": generator["provider_url"],
     "reused_declarations": ["derivedGeneratorFinset", "mem_derivedGeneratorFinset_iff_prime"]},
]
assert all(digest(BASE / row["path"]) == row["sha256"] for row in native_sources)
local_deps = []
for stem in ["JointPlacementCredit", "NativePromotionMUR", "CreditBankGrowth"]:
    path = BASE / ("MURClosure/" + stem + ".lean")
    local_deps.append({"module": "MURClosure." + stem,
                       "path": str(path.relative_to(BASE)), "sha256": digest(path)})
provenance = {
    "module": MODULE, "source_path": str(SOURCE.relative_to(BASE)), "source_sha256": digest(SOURCE),
    "native_sources": native_sources, "local_dependencies": local_deps,
    "credit_growth_receipt": str(growth_receipt_path.relative_to(BASE)),
    "credit_growth_receipt_sha256": digest(growth_receipt_path),
    "existing_physical_apis_reused": [
        "jointComplementOwnerRow", "jointProperCredit_subset_rejected",
        "jointOwnedCofactors_subset_owned", "murUpper_owned_reflection_bounds",
        "jointNovelCredit", "jointCreditUnion_insert_card"
    ],
    "native_step_orientation": "s.p_next < s.p_after; h_adj excludes prime values strictly between them. The next contiguous credit bank inserts s.p_after.",
    "prime_bank_scope": "The exact native derivedGeneratorFinset includes every prime through its cutoff, including two and three. No completeness claim about W_n is needed.",
    "physical_guard": "For M>=3 and prime outer p, existing upper-product bounds give M < 2M-p*k <= 2M-3 on the joint carrier. Thus reflected addresses exceed one without an added occupancy premise.",
    "square_guard": "Novel proper strikes retain r^2<=g. For physical composite reflected LPF-r rows, Nat.minFac_sq_le_self proves the same onset; reflected prime r is excluded.",
    "scope": "Exact next-prime admission and reflected-LPF ownership; no positive novelty or uniform tail margin is asserted.",
    "native_or_prior_sources_modified": False,
}
provenance_path = VERIFY / "CreditCutoffPromotionSources.json"
provenance_path.write_text(json.dumps(provenance, indent=2) + "\n")
receipt = {
    "module": MODULE, "source_sha256": digest(SOURCE),
    "public_theorem_count": len(names), "theorems": names,
    "public_definition_count": 0, "private_helper_theorem_count": 0,
    "source_lines": len(source_text.splitlines()),
    "warningAsError": True, "verification": results,
    "audit_source": str(audit.relative_to(BASE)), "audit_source_sha256": digest(audit),
    "axiom_audit": axiom_map, "axioms": sorted(dependencies), "all_public_theorems_audited": True,
    "new_source_forbidden_identifiers": hits, "resource_overrides": [], "autoImplicit": False,
    "native_sources_modified": False, "other_local_sources_modified": False,
    "source_provenance": str(provenance_path.relative_to(BASE)),
    "source_provenance_sha256": digest(provenance_path),
    "credit_bank_complete_through_cutoff": True, "cofactor_rank_cutoff": False,
    "positive_novelty_asserted": False, "uniform_margin_asserted": False,
    "scope_notes": [
        "Native p_next-to-p_after admission inserts precisely p_after into the contiguous prime bank.",
        "The generic raw set identity keeps the explicit proper square onset and identifies novelty by the actual reflected minFac.",
        "On a reflected carrier above one, new proper credit equals jointComplementOwnerRow, retaining compositeness and excluding the prime seed.",
        "The actual upper-carrier specialization derives the physical reflection guard from existing owned-product interval bounds.",
        "The final cardinal identity uses CreditBankGrowth's exact insertion balance and counts the new LPF row once; no overlap-independence hypothesis is used.",
        "The row may be empty. No quantitative lower bound on admission or all-target closure follows from this identity alone."
    ],
}
receipt_path = VERIFY / "CreditCutoffPromotionVerification.json"
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"module": MODULE, "source_sha256": receipt["source_sha256"],
                  "public_theorem_count": len(names), "axioms": sorted(dependencies),
                  "receipt_sha256": digest(receipt_path), "status": "passed"}))

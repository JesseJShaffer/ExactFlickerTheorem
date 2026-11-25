#!/usr/bin/env python3
"""Verify the supplied MURClosure package in an already prepared Lean project.

Requires Python 3.10+, Lean 4.36.0, the pinned Mathlib checkout/cache, and
leanchecker from the same toolchain.  This script does not fetch packages, run
lake update/cache get, rewrite sources, or rebuild the native ExactFlicker
kernel.  A standalone run excludes MURClosure/Native*.lean.  --native-root adds
those adapters and requires the recorded native sources and compiled objects.

Example:
  python verify.py /path/to/prepared/project --source-root /path/to/package \
    --output-dir /path/to/new-verification-output
  python verify.py /path/to/prepared/project --source-root /path/to/package \
    --output-dir /path/to/new-native-output --native-root /path/to/native/kernel

Output directories must be new: previous evidence is never overwritten.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


LEAN_VERSION = "4.36.0"
MATHLIB_REVISION = "8f0b06a5e55dda386538d4d631fca67d6a523055"
BASE_NAMESPACE = "FiveUP.MUR.ReciprocalCofactor"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = {"sorry", "admit", "decide", "native_decide", "axiom"}
EXAMPLE_MODULES = (
    "Verification.Examples",
    "Verification.NewtonPrefixExample",
    "Verification.NewtonBudgetExample",
)


def fail(message: str) -> None:
    raise RuntimeError(message)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_and_strings(text: str) -> str:
    """Mask Lean comments and string literals, retaining offsets/newlines.

    Lean block comments nest.  Both ordinary quoted strings and raw r#"..."#
    strings are masked.  A forbidden word in prose or a string is therefore not
    mistaken for executable Lean.  Identifier tokens are checked afterwards;
    names such as ``DecidablePred`` or ``some_decide_related_name`` are distinct.
    """
    out = list(text)
    n = len(text)
    i = 0

    def blank(a: int, b: int) -> None:
        for j in range(a, b):
            if text[j] not in "\r\n":
                out[j] = " "

    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            blank(i, end)
            i = end
        elif text.startswith("/-", i):
            start = i
            depth = 1
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                fail("Unterminated Lean block comment")
            blank(start, i)
        else:
            raw = re.match(r'r(#+)?"', text[i:]) if text[i] == "r" else None
            if raw and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
                start = i
                close = '"' + (raw.group(1) or "")
                end = text.find(close, i + len(raw.group(0)))
                if end < 0:
                    fail("Unterminated Lean raw string")
                i = end + len(close)
                blank(start, i)
            elif text[i] == '"':
                start = i
                i += 1
                while i < n:
                    if text[i] == "\\":
                        i += 2
                    elif text[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
                else:
                    fail("Unterminated Lean string")
                blank(start, min(i, n))
            else:
                i += 1
    return "".join(out)


def inspect_source(path: Path) -> dict:
    source = path.read_text(encoding="utf-8")
    clean = strip_comments_and_strings(source)
    banned = []
    for token in re.finditer(r"[A-Za-z_][A-Za-z0-9_']*", clean):
        if token.group() in FORBIDDEN_TOKENS:
            banned.append({"token": token.group(), "line": clean.count("\n", 0, token.start()) + 1})
    if banned:
        fail(f"Forbidden Lean tokens in {path}: {banned}")
    if not re.search(r"(?m)^set_option\s+autoImplicit\s+false\s*$", clean):
        fail(f"Expected explicit set_option autoImplicit false in {path}")

    # These files use ordinary top-level namespace/section commands.  The parser
    # follows their stack; private helper theorems are excluded intentionally.
    stack = []
    namespace = ""
    declarations = []
    for line_number, line in enumerate(clean.splitlines(), 1):
        command = re.match(r"^(namespace|section)(?:\s+([^\s]+))?\s*$", line)
        if command:
            kind, name = command.group(1), command.group(2) or ""
            if kind == "namespace" and not name:
                fail(f"Unnamed namespace in {path}:{line_number}")
            stack.append((kind, name, namespace))
            if kind == "namespace":
                namespace = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(filter(None, (namespace, name)))
            continue
        end = re.match(r"^end(?:\s+([^\s]+))?\s*$", line)
        if end:
            if not stack:
                fail(f"Unmatched end in {path}:{line_number}")
            kind, name, previous = stack.pop()
            label = end.group(1)
            if label and label not in {name, name.split(".")[-1], namespace}:
                fail(f"Unexpected end label in {path}:{line_number}: {label}")
            namespace = previous
            continue
        theorem = re.match(
            r"^(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)"
            r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
            line,
        )
        if theorem:
            if "private" in theorem.group(1).split():
                continue
            name = theorem.group(2)
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(filter(None, (namespace, name)))
            if not (full.startswith(BASE_NAMESPACE + ".")):
                fail(f"Unexpected public theorem namespace in {path}:{line_number}: {full}")
            declarations.append(full)
    if stack:
        fail(f"Unclosed namespace/section while inspecting {path}")
    imports = []
    for line in clean.splitlines():
        match = re.match(r"^(?:public\s+)?import\s+(.+)$", line)
        if match:
            imports.extend(match.group(1).split())
    return {"sha256": digest(path), "public_theorems": declarations, "imports": imports}


def run(command: list[str], *, cwd: Path, env: dict, log: Path | None = None) -> str:
    result = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if log:
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(output, encoding="utf-8")
    if result.returncode:
        fail(f"Command failed ({result.returncode}): {' '.join(command)}\n{output[-5000:]}")
    if re.search(r"(?m)^.*\bwarning:", output):
        fail(f"Compiler warning treated as a verification failure; see {log}\n{output[-3000:]}")
    return result.stdout


def locate_mathlib(project: Path) -> Path:
    manifest_path = project / "lake-manifest.json"
    if not manifest_path.is_file():
        fail(f"Missing existing Lake manifest: {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if (project / "Mathlib").is_dir() and manifest.get("name") == "mathlib":
        return project
    for package in manifest.get("packages", []):
        if package.get("name") == "mathlib":
            if package.get("type") == "path":
                return (project / package["dir"]).resolve()
            return (project / manifest.get("packagesDir", ".lake/packages") / "mathlib").resolve()
    fail("Could not identify the project's existing Mathlib dependency")


def require_prepared_dependencies(project: Path, env: dict) -> None:
    """Fail before Lake could materialize an absent or wrong-revision package."""
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest.get("packages", []):
        if package.get("type") == "path":
            path = (project / package["dir"]).resolve()
        else:
            path = (project / manifest.get("packagesDir", ".lake/packages") / package["name"]).resolve()
        if not path.is_dir():
            fail(f"Dependency is not prepared: {path}. Prepare it outside this verifier.")
        if package.get("type") == "git":
            revision = run(["git", "-C", str(path), "rev-parse", "HEAD"], cwd=project, env=env).strip()
            if revision != package.get("rev"):
                fail(f"Dependency revision differs from Lake manifest: {package['name']}. Prepare it outside this verifier.")


def order_modules(modules: dict[str, Path], inspected: dict[str, dict]) -> list[str]:
    remaining = set(modules)
    done = []
    while remaining:
        ready = sorted(name for name in remaining if all(dep not in remaining for dep in inspected[name]["imports"]))
        if not ready:
            fail(f"Local import cycle: {sorted(remaining)}")
        for name in ready:
            for dep in inspected[name]["imports"]:
                if dep.startswith(("MURClosure.", "Verification.")) and dep not in modules:
                    fail(f"Missing supplied local dependency {dep}, imported by {name}")
            done.append(name)
            remaining.remove(name)
    return done


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project_root", type=Path, help="Existing prepared Lean4.36.0 project with pinned Mathlib")
    parser.add_argument("--source-root", type=Path, help="Directory containing MURClosure/ and Verification/")
    parser.add_argument("--output-dir", type=Path, help="New directory for objects, logs, generated audit, and summary JSON")
    parser.add_argument("--native-root", type=Path, help="Optional already compiled, source-matched ExactFlicker kernel")
    parser.add_argument("--threads", type=int, default=6, choices=range(1, 7))
    args = parser.parse_args()
    project = args.project_root.resolve()
    if not any((project / name).is_file() for name in ("lakefile.lean", "lakefile.toml")):
        fail(f"No Lake project at {project}")
    sources = args.source_root
    if sources is None:
        sources = next((p for p in (Path(__file__).resolve().parent, Path(__file__).resolve().parent.parent)
                        if (p / "MURClosure").is_dir() and (p / "Verification").is_dir()), None)
    if sources is None:
        fail("Pass --source-root pointing to the supplied MURClosure and Verification directories")
    sources = sources.resolve()
    output = (args.output_dir or sources / ("verification_" + dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))).resolve()
    if output.exists():
        fail(f"Output directory already exists; choose a new directory: {output}")
    output.mkdir(parents=True)
    logs = output / "logs"
    logs.mkdir()
    environment_path = Path(__file__).resolve().with_name("environment.json")
    baseline = json.loads(environment_path.read_text(encoding="utf-8"))

    modules = {}
    for path in sorted((sources / "MURClosure").rglob("*.lean")):
        if path.name.startswith("Native") and args.native_root is None:
            continue
        modules[".".join(path.relative_to(sources).with_suffix("").parts)] = path
    for name in EXAMPLE_MODULES:
        path = sources.joinpath(*name.split(".")).with_suffix(".lean")
        if not path.is_file():
            fail(f"Missing supplied verification example: {path}")
        modules[name] = path
    if not modules or not (sources / "MURClosure/ReciprocalWindow.lean").is_file():
        fail("Missing supplied MURClosure sources")
    inspected = {name: inspect_source(path) for name, path in modules.items()}
    ordered = order_modules(modules, inspected)
    names = [name for module in ordered for name in inspected[module]["public_theorems"]]
    if len(names) != len(set(names)):
        fail("Duplicate fully qualified public theorem names")

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.threads)
    if hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"):
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:args.threads])
    require_prepared_dependencies(project, env)
    mathlib = locate_mathlib(project)
    revision = run(["git", "-C", str(mathlib), "rev-parse", "HEAD"], cwd=project, env=env).strip()
    if revision != MATHLIB_REVISION:
        fail(f"Mathlib revision mismatch: expected {MATHLIB_REVISION}, found {revision}")
    if not (mathlib / ".lake/build/lib/lean/Mathlib.olean").is_file():
        fail("The existing Mathlib cache is incomplete; prepare it outside this verifier")
    probe_code = (
        "import os,shutil,json; print(json.dumps({"
        "'lean':shutil.which('lean'),'checker':shutil.which('leanchecker'),"
        "'env':{k:os.environ[k] for k in ['PATH','LEAN_PATH','LEAN_SYSROOT',"
        "'LD_LIBRARY_PATH','DYLD_LIBRARY_PATH'] if k in os.environ}}))"
    )
    probe = json.loads(run(["lake", "env", sys.executable, "-c", probe_code], cwd=project, env=env,
                           log=logs / "lake_environment.log"))
    env.update(probe["env"])
    if not probe["lean"] or not probe["checker"]:
        fail("Both lean and leanchecker must already be available in the project's toolchain")
    lean = Path(probe["lean"]).resolve()
    checker = Path(probe["checker"]).resolve()
    if lean.parent != checker.parent:
        fail("leanchecker must come from the same toolchain directory as lean")
    version = run([str(lean), "--version"], cwd=project, env=env, log=logs / "lean_version.log").strip()
    match = re.search(r"Lean \(version ([^,\s]+)", version)
    if not match or match.group(1) != LEAN_VERSION:
        fail(f"Expected Lean {LEAN_VERSION}; found {version}")
    old_paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    resolved_mathlib = next((p / "Mathlib.olean" for p in old_paths if (p / "Mathlib.olean").is_file()), None)
    if resolved_mathlib != (mathlib / ".lake/build/lib/lean/Mathlib.olean").resolve():
        fail("Lake's effective Mathlib object path does not match the pinned checkout")

    native_status = {"enabled": args.native_root is not None, "upstream_rebuilt_by_this_run": False}
    search_paths = [str(output), str(sources)]
    if args.native_root is not None:
        native = args.native_root.resolve()
        hashes = baseline["recorded_native_build"]["source_sha256_by_module"]
        for name, expected in hashes.items():
            path = native.joinpath(*name.split(".")).with_suffix(".lean")
            if not path.is_file() or digest(path) != expected:
                fail(f"Native source does not match the recorded baseline: {name}")
            if not path.with_suffix(".olean").is_file():
                fail(f"Native object is missing: {name}; prepare the native build outside this verifier")
        search_paths.append(str(native))
        native_status["source_hashes_matched"] = len(hashes)
        native_status["objects_present"] = len(hashes)
    env["LEAN_PATH"] = os.pathsep.join(search_paths + [str(p) for p in old_paths])

    print(f"Verifying {len(ordered)} modules and {len(names)} public theorems ({'native adapters included' if args.native_root else 'standalone only'}).", flush=True)
    for module in ordered:
        obj = output.joinpath(*module.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run([str(lean), "-R", str(sources), str(modules[module]), "-DwarningAsError=true", "-o", str(obj)],
            cwd=project, env=env, log=logs / (module + ".compile.log"))
        print(f"Compiled {module}", flush=True)

    audit = output / "Audit.lean"
    audit.write_text("\n".join("import " + name for name in ordered) +
                     "\n\nset_option autoImplicit false\n\n" +
                     "\n".join("#print axioms " + name for name in names) + "\n", encoding="utf-8")
    audit_output = run([str(lean), "-R", str(output), str(audit), "-DwarningAsError=true", "-o", str(output / "Audit.olean")],
                       cwd=project, env=env, log=logs / "axioms.log")
    findings = {}
    for item in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_output):
        findings[item.group(1)] = sorted(x.strip() for x in item.group(2).split(",") if x.strip())
    for item in re.finditer(r"'([^']+)' does not depend on any axioms", audit_output):
        findings[item.group(1)] = []
    if set(findings) != set(names):
        fail(f"Incomplete or unexpected axiom output. Missing: {sorted(set(names)-set(findings))}; unexpected: {sorted(set(findings)-set(names))}")
    for name, axioms in findings.items():
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            fail(f"Disallowed transitive axioms in {name}: {sorted(unexpected)}")
    print(f"Axiom allowlist passed for all {len(names)} public theorems.", flush=True)
    for module in ordered:
        run([str(checker), "-v", module], cwd=project, env=env, log=logs / (module + ".leanchecker.log"))
    print(f"Independent kernel replay passed for all {len(ordered)} modules.", flush=True)
    for module, path in modules.items():
        if digest(path) != inspected[module]["sha256"]:
            fail(f"Source changed during verification: {module}")

    summary = {
        "status": "passed",
        "lean_version_output": version,
        "mathlib_revision": revision,
        "verification_scope": "standalone_and_native_adapters" if args.native_root else "standalone",
        "native_baseline": native_status,
        "module_order": ordered,
        "module_count": len(ordered),
        "public_theorem_count": len(names),
        "axiom_allowlist": sorted(ALLOWED_AXIOMS),
        "axioms_by_theorem": findings,
        "source_sha256_by_module": {name: inspected[name]["sha256"] for name in ordered},
        "public_theorem_count_by_module": {name: len(inspected[name]["public_theorems"]) for name in ordered},
        "new_source_forbidden_token_count": 0,
        "compiler_warning_count": 0,
        "compiler_error_count": 0,
        "independent_kernel_replay": "passed_for_every_selected_module",
        "sources_unchanged_during_verification": True,
        "upstream_native_modules_recompiled": 0,
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: {output / 'summary.json'}", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, KeyError) as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)

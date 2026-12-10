#!/usr/bin/env python3
"""
Standalone NFF-LAW-2c AST + File-Tree Research Lab Validator (v1.17.0 / R3.1).

Usage:
  python3 -B Tracking/Build_Audits/audit_nff_research_lab.py <path> [--mode eft|exploratory] [--json] [--require-receipt]

Supports:
  - Directory targets (<dir>): checks 0 .csv files, audits all .py files, and validates receipt JSONs.
  - Single .py file targets (<file.py>): audits only that .py file and its sibling .json receipt if present
    (without scanning unrelated scripts or files in the parent directory).

Exit codes:
  0 -> PASS (0 violations)
  1 -> FAIL (>= 1 violations)
  2 -> Usage / target not found error
"""
from __future__ import annotations

import argparse
import ast
import json
import re
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# Dynamic Ban Tables (built via concatenation to avoid self-match artifacts)
# ---------------------------------------------------------------------------

BANNED_EXACT_NAMES: Set[str] = {
    "build_" + "spf",
    "pure_" + "gcd",
    "my_" + "gcd",
    "gcd_" + "exec",
    "lpf_" + "arr",
    "spf_" + "arr",
    "spf_" + "table",
    "mobius_" + "table_1d",
    "Akat" + "suka",
    "rosser_" + "iwaniec",
    "selberg_" + "F",
    "buchstab_" + "f",
    "F_" + "upper",
    "f_" + "lower",
    "sieve_" + "upper",
    "sieve_" + "lower",
    "e_" + "gamma",
    "harm_" + "sum",
    "w_" + "42",
    "y_damp_" + "42",
    "ES_" + "Zeros",
    "ES" + "Zeros",
    "Fiber" + "Space",
    "Five" + "UP",
    "sym" + "py",
}

BANNED_MOD_ROOTS: Set[str] = {
    "sym" + "py",
    "c" + "sv",
    "ES_" + "Zeros",
    "ES" + "Zeros",
    "Fiber" + "Space",
    "Five" + "UP",
}

BANNED_MODULE_ATTRS: Dict[str, Set[str]] = {
    "math": {"g" + "cd"},
    "numpy": {"g" + "cd"},
    "mpmath": {"e" + "1"},
}

BANNED_ALIAS_ATTRS: Set[str] = {
    "math." + "gcd",
    "np." + "gcd",
    "numpy." + "gcd",
    "mp." + "e1",
    "mpmath." + "e1",
}

BANNED_FLAT_TABLE_NAMES: Set[str] = {
    "lpf",
    "spf",
    "lpf_" + "arr",
    "spf_" + "arr",
    "spf_" + "table",
}

EXPLORATORY_METRICS_KEYS: Set[str] = {
    "elapsed_seconds",
    "total_elapsed_ms",
    "timings_seconds",
    "scales",
    "scale_results",
    "results",
    "benchmarks",
    "trials",
    "summary",
    "guardrail",
    "guardrails",
    "metrics",
    "experiments",
    "ablation",
}


@dataclass
class Violation:
    file: str
    line: int
    rule: str
    detail: str

    def format_line(self) -> str:
        return f"{self.file}:{self.line}:{self.rule} - {self.detail}"


# ---------------------------------------------------------------------------
# AST Helpers
# ---------------------------------------------------------------------------


def _expr_contains_mod(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mod):
            return True
    return False


def _expr_var_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


def _is_divmod_like_call(node: ast.AST) -> Optional[Tuple[str, str]]:
    """If node is divmod(a, b) / pure_divmod(a, b) / shear_divmod(a, b) with Name args, return (a, b)."""
    if not isinstance(node, ast.Call):
        return None
    fn_name: Optional[str] = None
    if isinstance(node.func, ast.Name):
        fn_name = node.func.id
    elif isinstance(node.func, ast.Attribute):
        fn_name = node.func.attr
    if fn_name not in ("divmod", "pure_divmod", "shear_divmod"):
        return None
    if len(node.args) >= 2 and isinstance(node.args[0], ast.Name) and isinstance(node.args[1], ast.Name):
        return (node.args[0].id, node.args[1].id)
    return None


def _is_allowed_slice_step(step: ast.AST) -> bool:
    if isinstance(step, ast.Constant) and isinstance(step.value, int):
        return True
    if (
        isinstance(step, ast.UnaryOp)
        and isinstance(step.op, ast.USub)
        and isinstance(step.operand, ast.Constant)
        and step.operand.value == 1
    ):
        return True
    return False


def _expr_has_q_minus_one(node: ast.AST, env: Dict[str, ast.AST], visited: Optional[Set[str]] = None) -> bool:
    """True if AST expression (resolving local variable refs in env) contains `<name> - 1`."""
    if visited is None:
        visited = set()
    for sub in ast.walk(node):
        if (
            isinstance(sub, ast.BinOp)
            and isinstance(sub.op, ast.Sub)
            and isinstance(sub.left, ast.Name)
            and isinstance(sub.right, ast.Constant)
            and sub.right.value == 1
        ):
            return True
        if isinstance(sub, ast.Name) and sub.id in env and sub.id not in visited:
            visited.add(sub.id)
            if _expr_has_q_minus_one(env[sub.id], env, visited):
                return True
    return False


def _detect_euclidean_while(while_node: ast.While) -> Optional[str]:
    """
    Detect inline Euclidean GCD while loops (both tuple-swap `a, b = b, a % b`,
    `_, r = pure_divmod(x, y); x, y = y, r`, and sequential `r = a % b; a = b; b = r`),
    while allowing fixed-prime peeling (`while tmp % p == 0: tmp //= p`) and
    Wave-t dict hopping (`while cur > 1: ... q, u_cof, _ = rec`).
    """
    # Map remainder variable -> pair of inputs (x, y) from mod / divmod-like calls in loop body
    rem_vars: Dict[str, Set[str]] = {}
    simple_assigns: List[Tuple[str, str]] = []  # (target_name, rhs_name)
    tuple_swaps: List[Tuple[List[str], List[ast.AST]]] = []

    def _collect_stmts(stmts: List[ast.stmt]) -> None:
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1:
                tgt = st.targets[0]
                val = st.value
                if isinstance(tgt, ast.Name):
                    if isinstance(val, ast.Name):
                        simple_assigns.append((tgt.id, val.id))
                    elif isinstance(val, ast.BinOp) and isinstance(val.op, ast.Mod):
                        rem_vars[tgt.id] = _expr_var_names(val)
                elif isinstance(tgt, (ast.Tuple, ast.List)):
                    # Check _, r = divmod(x, y) or pure_divmod(x, y)
                    dm_args = _is_divmod_like_call(val)
                    if dm_args is not None and len(tgt.elts) >= 2 and isinstance(tgt.elts[1], ast.Name):
                        rem_vars[tgt.elts[1].id] = {dm_args[0], dm_args[1]}
                    elif isinstance(val, (ast.Tuple, ast.List)) and len(tgt.elts) == len(val.elts):
                        if all(isinstance(e, ast.Name) for e in tgt.elts):
                            tuple_swaps.append(
                                ([e.id for e in tgt.elts if isinstance(e, ast.Name)], list(val.elts))
                            )
            elif isinstance(st, ast.If):
                _collect_stmts(st.body)
                _collect_stmts(st.orelse)

    _collect_stmts(while_node.body)

    # Pattern 1: Tuple swap `a, b = b, a % b` or `x, y = y, r`
    for lhs_names, rhs_exprs in tuple_swaps:
        for i, tgt_a in enumerate(lhs_names):
            rhs_a = rhs_exprs[i]
            if isinstance(rhs_a, ast.Name) and rhs_a.id != tgt_a:
                src_b = rhs_a.id
                if src_b in lhs_names:
                    j = lhs_names.index(src_b)
                    rhs_b = rhs_exprs[j]
                    # Direct modulo expression in swap: `a, b = b, a % b`
                    if _expr_contains_mod(rhs_b):
                        rhs_vars = _expr_var_names(rhs_b)
                        if tgt_a in rhs_vars or src_b in rhs_vars:
                            return f"tuple Euclidean swap ({tgt_a}, {src_b})"
                    # Remainder variable computed from mod / divmod / pure_divmod
                    if isinstance(rhs_b, ast.Name) and rhs_b.id in rem_vars:
                        args = rem_vars[rhs_b.id]
                        if tgt_a in args and src_b in args:
                            return f"divmod/pure_divmod Euclidean swap ({tgt_a}, {src_b})"

    # Pattern 2: Sequential Euclidean swap `r = a % b; a = b; b = r`
    for r_var, args in rem_vars.items():
        receives_r = {t for (t, s) in simple_assigns if s == r_var}
        for tgt_b in receives_r:
            if tgt_b in args:
                # Check if some other arg `tgt_a` in `args` receives `tgt_b`
                for tgt_a, src in simple_assigns:
                    if src == tgt_b and tgt_a != tgt_b and tgt_a in args:
                        return f"sequential Euclidean swap ({tgt_a}, {tgt_b})"

    return None


def _audit_parseval_function(fn_node: ast.FunctionDef, rel_path: str, violations: List[Violation]) -> None:
    """
    Inside any function whose name contains 'parseval' or 'e2q', enforce zero
    heuristic (q - 1) denominators while allowing legitimate wOrthZ weights.
    """
    env: Dict[str, ast.AST] = {}
    reported_lines: Set[Tuple[int, str]] = set()

    def _add(line: int, rule: str, detail: str) -> None:
        key = (line, rule)
        if key not in reported_lines:
            reported_lines.add(key)
            violations.append(Violation(rel_path, line, rule, detail))

    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Assign) and len(sub.targets) == 1 and isinstance(sub.targets[0], ast.Name):
            var_name = sub.targets[0].id
            env[var_name] = sub.value
            if var_name.lower() in ("denom", "den", "divisor") and _expr_has_q_minus_one(sub.value, env):
                _add(
                    sub.lineno,
                    "BANNED_PARSEVAL_Q_MINUS_1_DENOM",
                    f"Heuristic (q - 1) denominator assignment `{var_name} = ...` inside `{fn_node.name}`",
                )
        elif isinstance(sub, ast.AnnAssign) and isinstance(sub.target, ast.Name) and sub.value is not None:
            var_name = sub.target.id
            env[var_name] = sub.value
            if var_name.lower() in ("denom", "den", "divisor") and _expr_has_q_minus_one(sub.value, env):
                _add(
                    sub.lineno,
                    "BANNED_PARSEVAL_Q_MINUS_1_DENOM",
                    f"Heuristic (q - 1) denominator assignment `{var_name} = ...` inside `{fn_node.name}`",
                )

    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.Div, ast.FloorDiv)):
            if _expr_has_q_minus_one(sub.right, env):
                _add(
                    sub.lineno,
                    "BANNED_PARSEVAL_Q_MINUS_1_DIV",
                    f"Heuristic `/ (q - 1)` denominator inside `{fn_node.name}`",
                )
        elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "Fraction":
            if len(sub.args) >= 2 and _expr_has_q_minus_one(sub.args[1], env):
                _add(
                    sub.lineno,
                    "BANNED_PARSEVAL_Q_MINUS_1_FRACTION",
                    f"Heuristic `Fraction(..., q - 1)` denominator inside `{fn_node.name}`",
                )


def audit_python_file(py_path: Path, rel_path: str) -> List[Violation]:
    violations: List[Violation] = []
    try:
        src = py_path.read_text(encoding="utf-8")
    except OSError as exc:
        return [Violation(rel_path, 1, "READ_ERROR", str(exc))]

    try:
        tree = ast.parse(src, filename=str(py_path))
    except SyntaxError as exc:
        return [Violation(rel_path, exc.lineno or 1, "SYNTAX_ERROR", exc.msg)]

    # Track import aliases so `import math as m; m.gcd(...)` or `import sympy as sp` are caught
    alias_to_module: Dict[str, str] = {}
    self_audit_ranges: List[Tuple[int, int]] = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name.startswith("self_audit"):
                end_ln = node.end_lineno or node.lineno
                self_audit_ranges.append((node.lineno, end_ln))
            if node.name in BANNED_EXACT_NAMES:
                violations.append(
                    Violation(rel_path, node.lineno, "BANNED_FUNCDEF", f"Banned function name `{node.name}`")
                )
            fn_low = node.name.lower()
            if ("parseval" in fn_low or "e2q" in fn_low) and isinstance(node, ast.FunctionDef):
                _audit_parseval_function(node, rel_path, violations)

        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound_name = alias.asname or root_mod
                alias_to_module[bound_name] = alias.name
                if root_mod in BANNED_MOD_ROOTS or alias.name in BANNED_ALIAS_ATTRS:
                    violations.append(
                        Violation(rel_path, node.lineno, "BANNED_IMPORT", f"Banned import `{alias.name}`")
                    )

        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in BANNED_MOD_ROOTS:
                violations.append(
                    Violation(rel_path, node.lineno, "BANNED_IMPORT_FROM", f"Banned import from `{mod}`")
                )
            banned_attrs_for_root = BANNED_MODULE_ATTRS.get(root_mod, set())
            for alias in node.names:
                if alias.name in BANNED_EXACT_NAMES or alias.name in banned_attrs_for_root:
                    violations.append(
                        Violation(
                            rel_path,
                            node.lineno,
                            "BANNED_IMPORT_SYMBOL",
                            f"Banned imported symbol `{alias.name}` from `{mod}`",
                        )
                    )

        elif isinstance(node, ast.Attribute):
            if node.attr in BANNED_EXACT_NAMES:
                violations.append(
                    Violation(rel_path, node.lineno, "BANNED_ATTR", f"Banned attribute `.{node.attr}`")
                )
            if node.attr == "to_" + "csv":
                violations.append(
                    Violation(rel_path, node.lineno, "BANNED_CSV_OUTPUT", "Banned CSV export call")
                )
            if isinstance(node.value, ast.Name):
                base_id = node.value.id
                resolved_mod = alias_to_module.get(base_id, base_id)
                resolved_root = resolved_mod.split(".")[0]
                full = f"{base_id}.{node.attr}"
                if (
                    full in BANNED_ALIAS_ATTRS
                    or resolved_root in BANNED_MOD_ROOTS
                    or node.attr in BANNED_MODULE_ATTRS.get(resolved_root, set())
                ):
                    violations.append(
                        Violation(
                            rel_path,
                            node.lineno,
                            "BANNED_MODULE_ATTR",
                            f"Banned module attribute `{base_id}.{node.attr}` (resolved `{resolved_mod}.{node.attr}`)",
                        )
                    )

        elif isinstance(node, ast.Name):
            if node.id in BANNED_EXACT_NAMES:
                violations.append(
                    Violation(rel_path, node.lineno, "BANNED_NAME", f"Banned identifier `{node.id}`")
                )

        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                has_mod_kw = any(kw.arg == "mod" for kw in node.keywords)
                if len(node.args) >= 3 or has_mod_kw:
                    violations.append(
                        Violation(rel_path, node.lineno, "BANNED_POW_3ARG", "Banned 3-arg `pow(a, b, m)` modular exponentiation")
                    )

        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in BANNED_FLAT_TABLE_NAMES:
                violations.append(
                    Violation(
                        rel_path,
                        node.lineno,
                        "BANNED_FLAT_LPF_TABLE",
                        f"Banned flat lookup indexing `{node.value.id}[...]`",
                    )
                )

        elif isinstance(node, ast.Slice):
            if node.step is not None and not _is_allowed_slice_step(node.step):
                violations.append(
                    Violation(
                        rel_path,
                        getattr(node, "lineno", 1),
                        "BANNED_VAR_STEP_SLICE",
                        "Banned variable-step slice `[...::step]` (sieve stride)",
                    )
                )

        elif isinstance(node, ast.While):
            euc_reason = _detect_euclidean_while(node)
            if euc_reason is not None:
                violations.append(
                    Violation(
                        rel_path,
                        node.lineno,
                        "BANNED_EUCLIDEAN_WHILE",
                        f"Banned inline Euclidean GCD loop: {euc_reason}",
                    )
                )

        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            names = set()
            if isinstance(node.left, ast.Name):
                names.add(node.left.id)
            if isinstance(node.right, ast.Name):
                names.add(node.right.id)
            if ("e_" + "gamma") in names and ("harm_" + "sum") in names:
                violations.append(
                    Violation(
                        rel_path,
                        node.lineno,
                        "BANNED_TEXTBOOK_SIEVE_EXPR",
                        "Banned textbook Euler-harmonic sieve product expression",
                    )
                )

    # Supplementary line-by-line regex checks ONLY outside `def self_audit*` bodies
    def _in_self_audit(ln: int) -> bool:
        return any(lo <= ln <= hi for lo, hi in self_audit_ranges)

    regex_rules: List[Tuple[str, str, str]] = [
        ("BANNED_PARSEVAL_Q_MINUS_1_DENOM", r"\b" + "de" + r"nom\s*=\s*\(*\s*q\s*-\s*1\b", "Heuristic (q - 1) denominator"),
        ("BANNED_PARSEVAL_Q_MINUS_1_DIV", r"\b1(?:\.0)?\s*/\s*\(*\s*q\s*-\s*1\b", "Heuristic reciprocal (q - 1) denominator"),
        ("BANNED_TEXTBOOK_SIEVE_EXPR", r"\b" + "e_" + "gamma" + r"\s*\*\s*" + "harm_" + "sum" + r"\b", "Banned Euler-harmonic product"),
        ("BANNED_TEXTBOOK_SIEVE_EXPR", r"Y\^\{-?" + "w_" + "42" + r"\}", "Banned Y-w42 damping expression"),
        ("BANNED_CSV_OUTPUT", r"\." + "to_" + "csv" + r"\b", "Banned CSV export method"),
    ]
    for lineno, line_text in enumerate(src.splitlines(), start=1):
        if _in_self_audit(lineno):
            continue
        for rule, pat, msg in regex_rules:
            m = re.search(pat, line_text)
            if m:
                violations.append(Violation(rel_path, lineno, rule, f"{msg} (`{m.group(0)}`)"))

    # Deduplicate exact (file, line, rule) hits and sort deterministically
    deduped: List[Violation] = []
    seen: Set[Tuple[str, int, str]] = set()
    for v in violations:
        key = (v.file, v.line, v.rule)
        if key not in seen:
            seen.add(key)
            deduped.append(v)
    deduped.sort(key=lambda v: (v.file, v.line, v.rule))
    return deduped


# ---------------------------------------------------------------------------
# Receipt JSON Validation
# ---------------------------------------------------------------------------


def validate_receipt_json(json_path: Path, rel_path: str, mode: str) -> List[Violation]:
    violations: List[Violation] = []
    try:
        raw = json_path.read_text(encoding="utf-8")
        data = json.loads(raw)
    except (OSError, json.JSONDecodeError) as exc:
        return [Violation(rel_path, 1, "INVALID_RECEIPT_JSON", str(exc))]

    if not isinstance(data, dict) or len(data) == 0:
        return [Violation(rel_path, 1, "EMPTY_RECEIPT_JSON", "Receipt JSON must be a non-empty JSON object")]

    if mode == "eft":
        if data.get("all_checks_ok") is not True:
            violations.append(
                Violation(
                    rel_path,
                    1,
                    "RECEIPT_ALL_CHECKS_NOT_TRUE",
                    f"`all_checks_ok` must be true in `--mode eft` (got {data.get('all_checks_ok')!r})",
                )
            )
        nor = data.get("native_operator_receipts")
        if not isinstance(nor, dict) or len(nor) == 0:
            violations.append(
                Violation(
                    rel_path,
                    1,
                    "MISSING_NATIVE_OPERATOR_RECEIPTS",
                    "Receipt JSON must contain a non-empty `native_operator_receipts` dict in `--mode eft`",
                )
            )
        else:
            for k, v in nor.items():
                if not isinstance(v, int) or isinstance(v, bool) or v <= 0:
                    violations.append(
                        Violation(
                            rel_path,
                            1,
                            "NON_POSITIVE_OPERATOR_RECEIPT",
                            f"`native_operator_receipts[{k!r}]` must be int > 0 (got {v!r})",
                        )
                    )
    else:  # exploratory
        if data.get("all_checks_ok") is False:
            violations.append(
                Violation(rel_path, 1, "RECEIPT_ALL_CHECKS_FALSE", "`all_checks_ok` is explicitly false")
            )
        if data.get("audit_passed") is False:
            violations.append(
                Violation(rel_path, 1, "RECEIPT_AUDIT_FAILED", "`audit_passed` is explicitly false")
            )
        self_audit = data.get("self_audit_nff_law_2c")
        if isinstance(self_audit, dict) and self_audit.get("audit_passed") is False:
            violations.append(
                Violation(
                    rel_path,
                    1,
                    "RECEIPT_SELF_AUDIT_FAILED",
                    "`self_audit_nff_law_2c.audit_passed` is explicitly false",
                )
            )
        has_honest_key = any(k in data for k in EXPLORATORY_METRICS_KEYS)
        if not has_honest_key:
            violations.append(
                Violation(
                    rel_path,
                    1,
                    "EXPLORATORY_RECEIPT_MISSING_METRICS",
                    "Exploratory receipt JSON lacks standard timing/scaling/metrics keys "
                    "(e.g. `elapsed_seconds`, `scales`, `results`, `summary`, `guardrails`)",
                )
            )
    return violations


# ---------------------------------------------------------------------------
# Target Discovery & Audit Orchestration
# ---------------------------------------------------------------------------


def _find_receipt_jsons(dir_path: Path) -> List[Path]:
    all_json = sorted(
        p
        for p in dir_path.rglob("*.json")
        if "__pycache__" not in p.parts and not p.name.startswith("baseline")
    )
    preferred = [
        p for p in all_json if p.name.startswith("receipt") or p.name.endswith("_gate_g0.json")
    ]
    return preferred if preferred else all_json


def audit_target(target: Path, mode: str, require_receipt: bool) -> Dict[str, Any]:
    violations: List[Violation] = []
    py_files_audited: List[str] = []
    receipts_audited: List[str] = []
    csv_files_found: List[str] = []

    if target.is_file():
        if target.suffix == ".csv":
            rel = target.name
            csv_files_found.append(rel)
            violations.append(Violation(rel, 1, "BANNED_CSV_FILE", "CSV outputs are banned by NFF-LAW-2c"))
        elif target.suffix == ".py":
            rel = str(target)
            py_files_audited.append(rel)
            violations.extend(audit_python_file(target, rel))
            sibling_json = target.with_suffix(".json")
            if sibling_json.is_file():
                rel_json = str(sibling_json)
                receipts_audited.append(rel_json)
                violations.extend(validate_receipt_json(sibling_json, rel_json, mode))
            elif require_receipt:
                violations.append(
                    Violation(str(sibling_json), 1, "MISSING_SIBLING_RECEIPT", "Required sibling `.json` receipt missing")
                )
        elif target.suffix == ".json":
            rel_json = str(target)
            receipts_audited.append(rel_json)
            violations.extend(validate_receipt_json(target, rel_json, mode))
        else:
            violations.append(
                Violation(str(target), 1, "UNSUPPORTED_FILE_TYPE", f"Expected .py, .json, or directory, got `{target.suffix}`")
            )
    else:
        # Directory target
        for csv_p in sorted(p for p in target.rglob("*.csv") if "__pycache__" not in p.parts):
            rel = str(csv_p.relative_to(target))
            csv_files_found.append(rel)
            violations.append(Violation(rel, 1, "BANNED_CSV_FILE", "CSV outputs are banned by NFF-LAW-2c"))

        py_paths = sorted(p for p in target.rglob("*.py") if "__pycache__" not in p.parts)
        if not py_paths:
            violations.append(Violation(str(target), 1, "NO_PYTHON_FILES", "No .py files found in target directory"))
        for py_p in py_paths:
            rel = str(py_p.relative_to(target))
            py_files_audited.append(rel)
            violations.extend(audit_python_file(py_p, rel))

        receipt_paths = _find_receipt_jsons(target)
        if mode == "eft" and not receipt_paths:
            violations.append(
                Violation(str(target), 1, "MISSING_EFT_RECEIPT", "Directory in `--mode eft` must contain >= 1 receipt JSON")
            )
        elif mode == "exploratory" and require_receipt and not receipt_paths:
            violations.append(
                Violation(str(target), 1, "MISSING_EXPLORATORY_RECEIPT", "`--require-receipt` set but no receipt JSON found")
            )
        for rec_p in receipt_paths:
            rel = str(rec_p.relative_to(target))
            receipts_audited.append(rel)
            violations.extend(validate_receipt_json(rec_p, rel, mode))

    passed = len(violations) == 0
    return {
        "target": str(target),
        "mode": mode,
        "status": "PASS" if passed else "FAIL",
        "passed": passed,
        "python_files_audited": py_files_audited,
        "receipts_audited": receipts_audited,
        "csv_files_found": csv_files_found,
        "violation_count": len(violations),
        "violations": [asdict(v) for v in violations],
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Official NFF-LAW-2c AST + file-tree validator for EFT Python research labs."
    )
    parser.add_argument("path", help="Directory or .py/.json file to audit")
    parser.add_argument(
        "--mode",
        choices=("eft", "exploratory"),
        default="eft",
        help="Validation mode: `eft` (default, requires native_operator_receipts) or `exploratory`",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit structured JSON report")
    parser.add_argument(
        "--require-receipt",
        action="store_true",
        help="Require receipt JSON even on single .py file or exploratory targets",
    )
    args = parser.parse_args(argv)

    target = Path(args.path)
    if not target.exists():
        err = {"target": args.path, "status": "ERROR", "error": f"Path not found: {args.path}"}
        if args.as_json:
            print(json.dumps(err, indent=2))
        else:
            print(f"ERROR: Path not found: {args.path}", file=sys.stderr)
        return 2

    report = audit_target(target, args.mode, args.require_receipt)
    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"NFF-LAW-2c Audit [{report['status']}] | mode={report['mode']} | "
            f"target={report['target']} | py={len(report['python_files_audited'])} | "
            f"receipts={len(report['receipts_audited'])} | csv={len(report['csv_files_found'])} | "
            f"violations={report['violation_count']}"
        )
        for v in report["violations"]:
            print(f"  {v['file']}:{v['line']}:{v['rule']} - {v['detail']}")

    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

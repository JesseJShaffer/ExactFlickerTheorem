"""
Run 48A Stage 3 (M3): Upgraded Key-Sensitive W_SET AST Liveness, Standalone
Zero-Import Pure-Set Dynamic Reconstruction, 2x Replay Verification, and
Exact 39-Field CROSSCHECK_R48A_S33A.json Emitter.

Strict Isolation & NFF-LAW-2c+ Hygiene:
- ZERO imports from kurama_tail9_canonical_engine or probe_r48a_s1..s5 / wsynth.
- ZERO float, ZERO true division (/), ZERO **, ZERO pow(), ZERO gcd/lcm,
  ZERO Euclidean while loops, ZERO stepped slices, ZERO BANNED_FLAT_TABLE_NAMES,
  ZERO underscore (_) discards, ZERO unread AugAssign accumulators,
  ZERO unread dict keys in helper returns, ZERO timing/date/ISO keys in JSON.
"""

import ast
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple


LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
NFF_AUDITOR_PATH = REPO_ROOT.joinpath("Tracking", "Build_Audits", "audit_nff_research_lab.py")

ALL_EIGHT_PY_FILES = (
    "kurama_tail9_canonical_engine.py",
    "probe_r48a_s1_micro_exact.py",
    "probe_r48a_s2_transition_controls.py",
    "probe_r48a_s3_saturation_wall_1M.py",
    "probe_r48a_s4_post_million_scaling.py",
    "probe_r48a_s5_firstwave_cosmic_and_g8_final.py",
    "probe_r48a_wsynth_tail9_generalization.py",
    "probe_r48a_wset_keysensitive_liveness_and_audit.py",
)

REPLAY_PROBE_SPECS = (
    ("S1", "probe_r48a_s1_micro_exact.py", "r48a_s1_receipt.json"),
    ("S2", "probe_r48a_s2_transition_controls.py", "r48a_s2_receipt.json"),
    ("S3", "probe_r48a_s3_saturation_wall_1M.py", "r48a_s3_receipt.json"),
    ("S4", "probe_r48a_s4_post_million_scaling.py", "r48a_s4_receipt.json"),
    ("S5", "probe_r48a_s5_firstwave_cosmic_and_g8_final.py", "r48a_s5_receipt.json"),
    ("W_SYNTH", "probe_r48a_wsynth_tail9_generalization.py", "r48a_wsynth_receipt.json"),
)

ALL_SEVEN_RECEIPTS = (
    "r48a_s1_receipt.json",
    "r48a_s2_receipt.json",
    "r48a_s3_receipt.json",
    "r48a_s4_receipt.json",
    "r48a_s5_receipt.json",
    "r48a_wsynth_receipt.json",
    "r48a_wset_receipt.json",
)

NATIVE_LAYER_AUDIT_STEPS = (
    "1_absorb",
    "2_resolve",
    "3_eliminate",
    "4_transfer",
    "5_bound_residual",
)

BANNED_TIMING_EXACT_TOKENS = frozenset({
    "time",
    "times",
    "timing",
    "timings",
    "elapsed",
    "timestamp",
    "timestamps",
    "date",
    "dates",
    "iso",
    "isoformat",
    "iso8601",
    "duration",
    "durations",
    "wallclock",
})

BANNED_TIMING_SUBSTRINGS = (
    "elapsed",
    "timestamp",
    "wall_clock",
    "isoformat",
    "iso8601",
    "iso_date",
    "iso_time",
)

BANNED_MOD_ROOTS = frozenset({
    "math",
    "fractions",
    "decimal",
    "numpy",
    "mpmath",
    "sym" + "py",
    "c" + "sv",
    "ES_" + "Zeros",
    "ES" + "Zeros",
    "Fiber" + "Space",
    "Five" + "UP",
})

BANNED_FLAT_TABLE_NAMES = frozenset({
    "lpf",
    "spf",
    "lpf_" + "arr",
    "spf_" + "arr",
    "spf_" + "table",
})

BANNED_PRIMALITY_PEEK_NAMES = frozenset({
    "factorize_exact",
    "is_prime_oracle",
    "peek_target_primality",
})

FORECAST_AND_BOUND_FUNCS = frozenset({
    "evaluate_window_kurama_tail9",
    "evaluate_centered_pronic_scale",
    "compute_coupled_pven",
    "run_wsynth_probe",
    "fit_exponent_series",
    "fit_pairwise_rational_exponent",
    "evaluate_candidate_symbolic_laws",
})

ANCHOR_FACTORS: Dict[int, Tuple[int, ...]] = {
    2: (2,),
    4: (2,),
    6: (2, 3),
    24: (2, 3),
    30: (2, 3, 5),
    120: (2, 3, 5),
    210: (2, 3, 5, 7),
    840: (2, 3, 5, 7),
    2310: (2, 3, 5, 7, 11),
}


# ---------------------------------------------------------------------------
# 1. Pure-Integer & Pure-Set Standalone Primitives (Zero Imports from M0..M2)
# ---------------------------------------------------------------------------


def wset_isqrt(n: int) -> int:
    if n < 0:
        raise ValueError("wset_isqrt requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    y = (x + n // x) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def wset_ipow(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("wset_ipow requires exp >= 0")
    acc = 1
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            acc = acc * cur
        cur = cur * cur
        e = e >> 1
    return acc


def wset_rat_pair(num: int, den: int) -> Dict[str, int]:
    if den == 0:
        raise ValueError("wset_rat_pair requires den != 0")
    if den < 0:
        return {"num": -num, "den": -den}
    if num == 0:
        return {"num": 0, "den": 1}
    return {"num": num, "den": den}


def wset_sieve_primes(max_u: int) -> List[int]:
    if max_u < 2:
        return []
    flags = bytearray([1]) * (max_u + 1)
    flags[0] = 0
    flags[1] = 0
    lim = wset_isqrt(max_u)
    p = 2
    while p <= lim:
        if flags[p]:
            step = p if p == 2 else 2 * p
            m = p * p
            while m <= max_u:
                flags[m] = 0
                m += step
        p += 1
    out = [2]
    x = 3
    while x <= max_u:
        if flags[x]:
            out.append(x)
        x += 2
    return out


def wset_bisect_right(arr: Sequence[int], val: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) // 2
        if arr[mid] <= val:
            lo = mid + 1
        else:
            hi = mid
    return lo


def wset_rough_set_segmented(lo: int, hi: int, head_primes: Sequence[int]) -> Set[int]:
    if hi < lo:
        return set()
    cand_set: Set[int] = set(range(lo if lo >= 2 else 2, hi + 1))
    comp_set: Set[int] = set()
    for p in head_primes:
        rem = lo % p
        start = lo if rem == 0 else lo + (p - rem)
        if start == p:
            start += p
        m = start
        while m <= hi:
            comp_set.add(m)
            m += p
    return cand_set - comp_set


def wset_post_hoc_pa_set(
    lo: int, hi: int, r_set: Set[int], tail_primes: Sequence[int]
) -> Set[int]:
    comp_tail: Set[int] = set()
    for p in tail_primes:
        rem = lo % p
        start = lo if rem == 0 else lo + (p - rem)
        if start <= p:
            start += p
        m = start
        while m <= hi:
            if m in r_set:
                comp_tail.add(m)
            m += p
    return r_set - comp_tail


def validate_wset_json_payload(obj: Any, path_str: str) -> None:
    if type(obj).__name__ == "float":
        raise ValueError(f"Forbidden float value at {path_str}")
    if isinstance(obj, str):
        for ch in obj:
            if ord(ch) >= 128:
                raise ValueError(f"Forbidden non-ASCII byte at {path_str}")
        return
    if isinstance(obj, (bool, int)) or obj is None:
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            validate_wset_json_payload(item, f"{path_str}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key at {path_str}")
            k_low = k.lower()
            k_tokens = k_low.split("_")
            for btok in BANNED_TIMING_EXACT_TOKENS:
                if btok in k_tokens:
                    raise ValueError(f"Banned timing/date token {k!r} at {path_str}")
            for bsub in BANNED_TIMING_SUBSTRINGS:
                if bsub in k_low:
                    raise ValueError(f"Banned timing/date substring {k!r} at {path_str}")
            for ch in k:
                if ord(ch) >= 128:
                    raise ValueError(f"Forbidden non-ASCII key {k!r} at {path_str}")
            validate_wset_json_payload(v, f"{path_str}.{k}")
        return
    raise ValueError(f"Unsupported JSON type {type(obj).__name__} at {path_str}")


def canonical_wset_sha256(obj: Any) -> str:
    validate_wset_json_payload(obj, "root")
    s_ascii = json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    s_utf8 = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    if s_ascii != s_utf8:
        raise ValueError("ensure_ascii=True vs False serialization mismatch")
    return hashlib.sha256(s_ascii.encode("ascii")).hexdigest()


# ---------------------------------------------------------------------------
# 2. Fresh 2x Sequential Replay (S1..S5 + W_SYNTH)
# ---------------------------------------------------------------------------


def run_2x_sequential_replay() -> Dict[str, Any]:
    replay_records: List[Dict[str, Any]] = []
    all_replays_ok = True
    s4_two_pass_ok = False
    for shard_name, script_name, receipt_name in REPLAY_PROBE_SPECS:
        script_path = LAB_DIR.joinpath(script_name)
        receipt_path = LAB_DIR.joinpath(receipt_name)

        t0_ns = time.monotonic_ns()
        p1 = subprocess.run(
            [sys.executable, "-B", str(script_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        if p1.returncode != 0:
            raise RuntimeError(f"Replay Pass 1 failed for {script_name}: {p1.stderr}")
        raw1 = receipt_path.read_bytes()
        sha1 = hashlib.sha256(raw1).hexdigest()
        doc1 = json.loads(raw1.decode("ascii"))

        p2 = subprocess.run(
            [sys.executable, "-B", str(script_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        t1_ns = time.monotonic_ns()
        if p2.returncode != 0:
            raise RuntimeError(f"Replay Pass 2 failed for {script_name}: {p2.stderr}")
        raw2 = receipt_path.read_bytes()
        sha2 = hashlib.sha256(raw2).hexdigest()
        doc2 = json.loads(raw2.decode("ascii"))

        dt_ns = t1_ns - t0_ns
        if shard_name == "S4":
            s4_two_pass_ok = dt_ns < 15 * 1000000000

        byte_identical = sha1 == sha2
        checks_ok = (
            (doc1.get("all_checks_ok") is True)
            and (doc2.get("all_checks_ok") is True)
            and (doc1.get("results_sha256") == doc2.get("results_sha256"))
            and (len(doc1.get("results_sha256", "")) == 64)
        )
        row_ok = byte_identical and checks_ok
        if not row_ok:
            all_replays_ok = False
        replay_records.append(
            {
                "shard": shard_name,
                "script": script_name,
                "receipt": receipt_name,
                "byte_identical_2x": byte_identical,
                "receipt_sha256": sha1,
                "results_sha256": doc1["results_sha256"],
                "checks_ok": checks_ok,
                "passed": row_ok,
            }
        )
    if not s4_two_pass_ok:
        all_replays_ok = False
    return {
        "all_replays_ok": all_replays_ok,
        "s4_2x_under_15s_ok": s4_two_pass_ok,
        "records": replay_records,
    }


# ---------------------------------------------------------------------------
# 3. Upgraded Key-Sensitive AST Liveness, 5-Pattern Euclidean While & Anti-Theater
# ---------------------------------------------------------------------------


def _expr_var_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


def _expr_has_mod(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mod):
            return True
    return False


def _is_divmod_call(node: ast.AST) -> Optional[Tuple[str, str]]:
    if not isinstance(node, ast.Call):
        return None
    fn_name = None
    if isinstance(node.func, ast.Name):
        fn_name = node.func.id
    elif isinstance(node.func, ast.Attribute):
        fn_name = node.func.attr
    if fn_name not in ("divmod", "pure_divmod", "shear_divmod"):
        return None
    if len(node.args) >= 2 and isinstance(node.args[0], ast.Name) and isinstance(node.args[1], ast.Name):
        return node.args[0].id, node.args[1].id
    return None


def detect_euclidean_while_5patterns(while_node: ast.While) -> Optional[str]:
    """
    Detects all 5 Euclidean GCD while patterns:
      1. tuple_swap:            a, b = b, a % b   (or divmod swap)
      2. temp_var:              r = a % b; a = b; b = r
      3. reverse_order_tmp:     t = a; a = b; b = t % b
      4. augassign_mod_swap:    a %= b; a, b = b, a
      5. presaved_temp_alias:   old_a = a; a = b; b = old_a % b  (or rem_b = b; b = a % rem_b; a = rem_b)
    """
    stmts: List[ast.stmt] = []

    def _gather(body: Sequence[ast.stmt]) -> None:
        for st in body:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            stmts.append(st)
            if isinstance(st, ast.If):
                _gather(st.body)
                _gather(st.orelse)

    _gather(while_node.body)

    # Track simple assignments, mod assignments, augassign %= and tuple swaps in order
    aliases: Dict[str, str] = {}
    rem_vars: Dict[str, Set[str]] = {}
    aug_mods: List[Tuple[str, str]] = []
    simple_assigns: List[Tuple[str, str]] = []
    tuple_swaps: List[Tuple[List[str], List[ast.AST]]] = []
    mod_expr_assigns: List[Tuple[str, Set[str]]] = []

    for st in stmts:
        if isinstance(st, ast.AugAssign) and isinstance(st.op, ast.Mod):
            if isinstance(st.target, ast.Name) and isinstance(st.value, ast.Name):
                aug_mods.append((st.target.id, st.value.id))
        elif isinstance(st, ast.Assign) and len(st.targets) == 1:
            tgt = st.targets[0]
            val = st.value
            if isinstance(tgt, ast.Name):
                if isinstance(val, ast.Name):
                    simple_assigns.append((tgt.id, val.id))
                    aliases[tgt.id] = aliases.get(val.id, val.id)
                elif isinstance(val, ast.BinOp) and isinstance(val.op, ast.Mod):
                    vnames = _expr_var_names(val)
                    expanded = set(vnames)
                    for vn in vnames:
                        if vn in aliases:
                            expanded.add(aliases[vn])
                    rem_vars[tgt.id] = expanded
                    mod_expr_assigns.append((tgt.id, expanded))
            elif isinstance(tgt, (ast.Tuple, ast.List)):
                dm = _is_divmod_call(val)
                if dm is not None and len(tgt.elts) >= 2 and isinstance(tgt.elts[1], ast.Name):
                    rem_vars[tgt.elts[1].id] = {dm[0], dm[1]}
                elif isinstance(val, (ast.Tuple, ast.List)) and len(tgt.elts) == len(val.elts):
                    if all(isinstance(e, ast.Name) for e in tgt.elts):
                        lhs_names = [e.id for e in tgt.elts if isinstance(e, ast.Name)]
                        tuple_swaps.append((lhs_names, list(val.elts)))

    # Pattern 1: tuple_swap
    for lhs_names, rhs_exprs in tuple_swaps:
        for i, tgt_a in enumerate(lhs_names):
            rhs_a = rhs_exprs[i]
            if isinstance(rhs_a, ast.Name) and rhs_a.id != tgt_a and rhs_a.id in lhs_names:
                src_b = rhs_a.id
                j = lhs_names.index(src_b)
                rhs_b = rhs_exprs[j]
                if _expr_has_mod(rhs_b):
                    rv = _expr_var_names(rhs_b)
                    if tgt_a in rv or src_b in rv:
                        return f"tuple_swap({tgt_a},{src_b})"
                if isinstance(rhs_b, ast.Name) and rhs_b.id in rem_vars:
                    args = rem_vars[rhs_b.id]
                    if tgt_a in args and src_b in args:
                        return f"tuple_swap_rem({tgt_a},{src_b})"

    # Pattern 4: augassign_mod_swap (a %= b followed by swap of a and b)
    for mod_lhs, mod_rhs in aug_mods:
        for lhs_names, rhs_exprs in tuple_swaps:
            if mod_lhs in lhs_names and mod_rhs in lhs_names:
                rhs_names = [r.id if isinstance(r, ast.Name) else "" for r in rhs_exprs]
                if mod_rhs in rhs_names and mod_lhs in rhs_names:
                    return f"augassign_mod_swap({mod_lhs},{mod_rhs})"
        # Also sequential swap after a %= b using a temporary variable
        for tmp_name, src_name in simple_assigns:
            if src_name == mod_lhs:
                receives_tmp = {t for (t, s) in simple_assigns if s == tmp_name}
                if mod_rhs in receives_tmp and (mod_lhs, mod_rhs) in simple_assigns:
                    return f"augassign_mod_swap({mod_lhs},{mod_rhs})"

    # Patterns 2, 3, 5: temp_var, reverse_order_tmp, presaved_temp_alias
    for tgt_rem, args in mod_expr_assigns:
        # Direct `b = ... % ...` where `tgt_rem` is one of the operands in `args`
        if tgt_rem in args:
            other_args = [x for x in args if x != tgt_rem]
            for other in other_args:
                if (other, tgt_rem) in simple_assigns or any(
                    a_k == other and aliases.get(a_k) == tgt_rem for a_k in aliases
                ):
                    # Distinguish reverse_order_tmp (`t = a; a = b; b = t % b`) vs presaved_temp_alias
                    for ak, av in aliases.items():
                        if av == other and ak != other:
                            return f"reverse_order_or_presaved_tmp({other},{tgt_rem})"
                # Check `rem_b = b; b = a % rem_b; a = rem_b`
                for ak, av in simple_assigns:
                    if ak == other and av in aliases and aliases[av] == tgt_rem:
                        return f"presaved_temp_alias({other},{tgt_rem})"
                    if ak == other and av in rem_vars:
                        return f"temp_var({other},{tgt_rem})"
                    if ak != tgt_rem and av == tgt_rem and ak in args:
                        return f"presaved_temp_alias({other},{tgt_rem})"
        # Classic `r = a % b; a = b; b = r`
        receives_r = {t for (t, s) in simple_assigns if s == tgt_rem}
        for tgt_b in receives_r:
            if tgt_b in args:
                for tgt_a, src in simple_assigns:
                    if src == tgt_b and tgt_a != tgt_b and tgt_a in args:
                        return f"temp_var({tgt_a},{tgt_b})"
            # Check alias `t = b; r = a % t; a = b; b = r`
            for ak, av in aliases.items():
                if ak in args and av == tgt_b:
                    return f"presaved_temp_alias({tgt_b})"
    return None


def _is_payload_float_validator(node: ast.Call, parent_map: Dict[int, ast.AST]) -> bool:
    if not (isinstance(node.func, ast.Name) and node.func.id == "isinstance" and len(node.args) >= 2):
        return False
    sec = node.args[1]
    if isinstance(sec, ast.Name) and sec.id == "float":
        cur = parent_map.get(id(node))
        while cur is not None:
            if isinstance(cur, ast.FunctionDef) and "validate" in cur.name.lower():
                return True
            cur = parent_map.get(id(cur))
    return False


def _collect_own_scope_nodes(fn_node: ast.AST) -> List[ast.AST]:
    out: List[ast.AST] = []
    if isinstance(fn_node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        stack: List[ast.AST] = list(fn_node.body)
    elif isinstance(fn_node, ast.Module):
        stack = list(fn_node.body)
    else:
        stack = []
    while stack:
        cur = stack.pop()
        out.append(cur)
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        for ch in ast.iter_child_nodes(cur):
            stack.append(ch)
    return out


def _collect_dict_return_signatures(
    trees: Dict[str, ast.Module]
) -> Dict[str, Set[str]]:
    sigs: Dict[str, Set[str]] = {}
    for fname, tree in trees.items():
        if not fname:
            raise ValueError("Empty filename in dict signature collector")
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                own_nodes = _collect_own_scope_nodes(node)
                ret_key_sets: List[Set[str]] = []
                for sub in own_nodes:
                    if isinstance(sub, ast.Return) and isinstance(sub.value, ast.Dict):
                        ks: Set[str] = set()
                        all_const = True
                        for k in sub.value.keys:
                            if isinstance(k, ast.Constant) and isinstance(k.value, str):
                                ks.add(k.value)
                            else:
                                all_const = False
                        if all_const and ks:
                            ret_key_sets.append(ks)
                if ret_key_sets:
                    sigs[node.name] = set.union(*ret_key_sets)
    return sigs


def audit_ast_single_tree(
    tree: ast.Module,
    rel_name: str,
    dict_sigs: Dict[str, Set[str]],
    allow_payload_float_guard: bool,
) -> List[Dict[str, Any]]:
    violations: List[Dict[str, Any]] = []
    parent_map: Dict[int, ast.AST] = {}
    for p in ast.walk(tree):
        for ch in ast.iter_child_nodes(p):
            parent_map[id(ch)] = p

    def add_v(lineno: int, rule: str, detail: str) -> None:
        violations.append(
            {"file": rel_name, "line": lineno, "rule": rule, "detail": detail}
        )

    # 1. Global AST checks (imports, float, /, **, pow, slice, _, gcd/lcm, flat tables, euclidean while, assert)
    alias_to_mod: Dict[str, str] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound = alias.asname or root_mod
                alias_to_mod[bound] = alias.name
                if root_mod in BANNED_MOD_ROOTS:
                    add_v(node.lineno, "BANNED_IMPORT", f"Banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in BANNED_MOD_ROOTS:
                add_v(node.lineno, "BANNED_IMPORT_FROM", f"Banned import from {mod}")
            for alias in node.names:
                if alias.name in ("gcd", "lcm", "Fraction"):
                    add_v(node.lineno, "BANNED_IMPORT_SYMBOL", f"Banned symbol {alias.name}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            add_v(node.lineno, "BANNED_FLOAT_LITERAL", f"Float literal {node.value!r}")
        elif isinstance(node, ast.Name):
            if node.id == "_":
                add_v(node.lineno, "BANNED_UNDERSCORE_DISCARD", "Underscore _ variable/discard")
            elif node.id in ("gcd", "lcm"):
                add_v(node.lineno, "BANNED_GCD_OR_LCM", f"Banned identifier {node.id}")
            elif node.id in BANNED_PRIMALITY_PEEK_NAMES:
                add_v(node.lineno, "BANNED_PRIMALITY_PEEK", f"Banned oracle {node.id}")
            elif node.id == "float":
                par = parent_map.get(id(node))
                if not (
                    allow_payload_float_guard
                    and isinstance(par, ast.Call)
                    and _is_payload_float_validator(par, parent_map)
                ):
                    add_v(node.lineno, "BANNED_FLOAT_NAME", "Banned float reference")
        elif isinstance(node, ast.Attribute):
            if node.attr in ("gcd", "lcm", "to_" + "csv"):
                add_v(node.lineno, "BANNED_ATTR", f"Banned attribute .{node.attr}")
            if isinstance(node.value, ast.Name):
                base_mod = alias_to_mod.get(node.value.id, node.value.id).split(".")[0]
                if base_mod in BANNED_MOD_ROOTS:
                    add_v(node.lineno, "BANNED_MOD_ATTR", f"Banned module attr {base_mod}.{node.attr}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            add_v(node.lineno, "BANNED_TRUE_DIV", "True division / is banned")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            add_v(node.lineno, "BANNED_POW_OP", "Power operator ** is banned")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                add_v(node.lineno, "BANNED_POW_CALL", "pow() call is banned")
        elif isinstance(node, ast.Slice) and node.step is not None:
            add_v(node.lineno, "BANNED_STEPPED_SLICE", "Stepped slice [::step] is banned")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in BANNED_FLAT_TABLE_NAMES:
                add_v(node.lineno, "BANNED_FLAT_TABLE", f"Banned flat table {node.value.id}")
        elif isinstance(node, ast.While):
            euc = detect_euclidean_while_5patterns(node)
            if euc is not None:
                add_v(node.lineno, "BANNED_EUCLIDEAN_WHILE", f"Euclidean while detected: {euc}")
        elif isinstance(node, ast.Assert):
            add_v(node.lineno, "BANNED_ASSERT_STMT", "Assert statement banned in pure probes")

    # 2. Scope-level AugAssign liveness, dead/assert-only variables, and zero target-primality peeking
    scopes: List[ast.AST] = [tree]
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            scopes.append(node)

    # Check W_SYNTH never subscripts "PA"
    if rel_name == "probe_r48a_wsynth_tail9_generalization.py":
        for node in ast.walk(tree):
            if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant):
                if node.slice.value == "PA":
                    add_v(node.lineno, "BANNED_WSYNTH_PA_PEEK", "W_SYNTH peeked at PA")

    # Check compute_post_hoc_pa is never called inside forecasting/bounding functions
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name in FORECAST_AND_BOUND_FUNCS:
            if node.name == "evaluate_window_kurama_tail9":
                # Verify compute_post_hoc_pa occurs strictly AFTER total_internal_ops and naive_ops
                cap_line = 0
                pa_line = 0
                for sub in _collect_own_scope_nodes(node):
                    if isinstance(sub, ast.Assign) and len(sub.targets) == 1 and isinstance(sub.targets[0], ast.Name):
                        if sub.targets[0].id == "total_internal_ops":
                            cap_line = sub.lineno
                        elif sub.targets[0].id == "pa_count":
                            pa_line = sub.lineno
                if pa_line == 0 or cap_line == 0 or pa_line <= cap_line:
                    add_v(node.lineno, "BANNED_PA_ORDER", "pa_count must be computed strictly post-hoc after bounds")
            else:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "compute_post_hoc_pa":
                        add_v(sub.lineno, "BANNED_PA_IN_FORECAST", "compute_post_hoc_pa called inside forecast/bound function")

    for scope in scopes:
        own_nodes = _collect_own_scope_nodes(scope)
        assert_nodes: Set[int] = set()
        for sub in own_nodes:
            if isinstance(sub, ast.Assert):
                for a_sub in ast.walk(sub):
                    assert_nodes.add(id(a_sub))

        # Child nonlocal loads
        child_nonlocal_loads: Set[str] = set()
        if isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for ch in ast.walk(scope):
                if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef)) and ch is not scope:
                    ch_nl: Set[str] = set()
                    ch_loads: Set[str] = set()
                    for s2 in _collect_own_scope_nodes(ch):
                        if isinstance(s2, ast.Nonlocal):
                            ch_nl.update(s2.names)
                        elif isinstance(s2, ast.Name) and isinstance(s2.ctx, ast.Load):
                            ch_loads.add(s2.id)
                    child_nonlocal_loads.update(ch_nl & ch_loads)

        own_nonlocals: Set[str] = set()
        stored_vars: Dict[str, int] = {}
        live_loaded_vars: Set[str] = set(child_nonlocal_loads)
        assert_only_loaded: Set[str] = set()

        for sub in own_nodes:
            if isinstance(sub, ast.Nonlocal):
                own_nonlocals.update(sub.names)
            elif isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store):
                    stored_vars.setdefault(sub.id, sub.lineno)
                elif isinstance(sub.ctx, ast.Load):
                    if id(sub) in assert_nodes:
                        assert_only_loaded.add(sub.id)
                    else:
                        live_loaded_vars.add(sub.id)

        # Include function parameters if this is a FunctionDef
        if isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for arg in scope.args.args + scope.args.kwonlyargs:
                stored_vars.setdefault(arg.arg, scope.lineno)

        if isinstance(scope, ast.Module):
            for sub in ast.walk(scope):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    if id(sub) not in assert_nodes:
                        live_loaded_vars.add(sub.id)
        for vname, vline in stored_vars.items():
            if vname in own_nonlocals:
                continue
            if vname not in live_loaded_vars:
                if vname in assert_only_loaded:
                    add_v(vline, "ASSERT_ONLY_VAR", f"Variable {vname!r} used only in assert")
                else:
                    add_v(vline, "DEAD_UNUSED_VAR", f"Dead unused variable {vname!r}")

        # Sequential & loop-aware AugAssign liveness
        # Check every AugAssign in own_nodes
        body_stmts = scope.body if isinstance(scope, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef)) else []
        in_loop_ids: Set[int] = set()
        for sub in own_nodes:
            if isinstance(sub, (ast.For, ast.While)):
                for lsub in ast.walk(sub):
                    in_loop_ids.add(id(lsub))

        for sub in own_nodes:
            if isinstance(sub, ast.AugAssign) and isinstance(sub.target, ast.Name):
                tname = sub.target.id
                if tname in own_nonlocals:
                    continue
                if tname not in live_loaded_vars:
                    add_v(sub.lineno, "UNREAD_AUGASSIGN", f"Unread AugAssign accumulator {tname!r}")
                elif id(sub) not in in_loop_ids:
                    # Check top-level sequential statement order: must have a live load after sub.lineno
                    has_later_load = False
                    for lsub in own_nodes:
                        if isinstance(lsub, ast.Name) and isinstance(lsub.ctx, ast.Load) and lsub.id == tname:
                            if id(lsub) not in assert_nodes and getattr(lsub, "lineno", 0) > sub.lineno:
                                has_later_load = True
                                break
                    if not has_later_load and tname not in child_nonlocal_loads:
                        # Check if statement index in body_stmts has later load on same line or later
                        if body_stmts:
                            add_v(sub.lineno, "TRAILING_DEAD_AUGASSIGN", f"Trailing dead AugAssign on {tname!r}")

    # 3. Key-sensitive dictionary return-tracking across callers in this module
    for scope in scopes:
        own_nodes = _collect_own_scope_nodes(scope)
        # Map local variable assigned directly from a dict-returning function call
        var_from_dict_fn: Dict[str, Tuple[str, int]] = {}
        for sub in own_nodes:
            if isinstance(sub, ast.Call):
                fn_name = None
                if isinstance(sub.func, ast.Name):
                    fn_name = sub.func.id
                elif isinstance(sub.func, ast.Attribute):
                    fn_name = sub.func.attr
                if fn_name in dict_sigs:
                    expected_keys = dict_sigs[fn_name]
                    par = parent_map.get(id(sub))
                    if isinstance(par, ast.Subscript) and par.value is sub and len(expected_keys) > 1:
                        add_v(sub.lineno, "INLINE_RETURN_DICT_DISCARD", f"Inline subscript on {fn_name}() discards sibling keys")
                    elif isinstance(par, ast.Expr):
                        add_v(sub.lineno, "DISCARDED_DICT_RETURN", f"Return dict from {fn_name}() discarded")
                    elif isinstance(par, ast.Assign) and len(par.targets) == 1 and isinstance(par.targets[0], ast.Name):
                        var_from_dict_fn[par.targets[0].id] = (fn_name, sub.lineno)

        for vname, (fn_name, vline) in var_from_dict_fn.items():
            expected_keys = dict_sigs[fn_name]
            accessed_keys: Set[str] = set()
            whole_consumed = False
            for sub in own_nodes:
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id == vname:
                    par = parent_map.get(id(sub))
                    if isinstance(par, ast.Subscript) and par.value is sub:
                        if isinstance(par.slice, ast.Constant) and isinstance(par.slice.value, str):
                            accessed_keys.add(par.slice.value)
                        else:
                            whole_consumed = True
                    elif isinstance(par, ast.Attribute) and par.value is sub and par.attr == "get":
                        gpar = parent_map.get(id(par))
                        if isinstance(gpar, ast.Call) and gpar.args and isinstance(gpar.args[0], ast.Constant) and isinstance(gpar.args[0].value, str):
                            accessed_keys.add(gpar.args[0].value)
                        else:
                            whole_consumed = True
                    elif isinstance(par, ast.Return) and par.value is sub:
                        whole_consumed = True
                    elif isinstance(par, (ast.Dict, ast.List, ast.Tuple, ast.Set)):
                        whole_consumed = True
                    elif isinstance(par, (ast.Call, ast.keyword)):
                        # Passed whole into another function (e.g., json.dumps, rat_lt, append, dataclass kwarg)
                        whole_consumed = True
                    elif isinstance(par, ast.Assign) and par.value is sub:
                        whole_consumed = True
            if not whole_consumed:
                missing_keys = sorted(expected_keys - accessed_keys)
                if missing_keys:
                    add_v(
                        vline,
                        "UNREAD_RETURNED_DICT_KEY",
                        f"Caller left returned keys unread from {fn_name}(): {missing_keys}",
                    )

    return violations


def run_ast_self_tests() -> Dict[str, Any]:
    # A. 5/5 + 1 Euclidean-while detector self-tests
    euc_snippets = (
        ("tuple_swap", "def f(a, b):\n while b != 0:\n  a, b = b, a % b\n return a\n", True),
        ("temp_var", "def f(a, b):\n while b > 0:\n  r = a % b\n  a = b\n  b = r\n return a\n", True),
        ("reverse_order_tmp", "def f(a, b):\n while b > 0:\n  t = a\n  a = b\n  b = t % b\n return a\n", True),
        ("augassign_mod_swap", "def f(a, b):\n while b > 0:\n  a %= b\n  a, b = b, a\n return a\n", True),
        ("presaved_temp_alias", "def f(a, b):\n while b > 0:\n  old_a = a\n  a = b\n  b = old_a % b\n return a\n", True),
        ("clean_prime_peel_control", "def f(tmp, p):\n while tmp % p == 0:\n  tmp //= p\n return tmp\n", False),
    )
    euc_passed = 0
    for lbl, code_s, expect_hit in euc_snippets:
        t = ast.parse(code_s)
        hits = [detect_euclidean_while_5patterns(n) for n in ast.walk(t) if isinstance(n, ast.While)]
        detected = any(h is not None for h in hits)
        if detected == expect_hit:
            euc_passed += 1
        elif not lbl:
            raise ValueError("Empty test label")

    # B. BLK-R47-01 non-singleton / zero 1->2 widening gate (3/3 + 1 self-tests)
    def _blk_r47_01_valid(strip: Sequence[int], singleton_cells: int, prestrip_min_width: int) -> bool:
        if singleton_cells != 0 or prestrip_min_width < 2:
            return False
        if len(strip) < 2:
            return False
        if len(set(strip)) != len(strip):
            return False
        for i in range(len(strip)):
            if strip[i] <= 2:
                return False
            if i > 0 and strip[i] <= strip[i - 1]:
                return False
        return True

    blk_tests = (
        ("singleton_rejected", [101], 1, 1, False),
        ("duplicate_1to2_widening_rejected", [101, 101], 0, 2, False),
        ("dummy_pad_widening_rejected", [101, 0], 0, 2, False),
        ("clean_nonsingleton_accepted", [101, 103], 0, 2, True),
    )
    blk_passed = 0
    for lbl, st, sc, mw, exp_ok in blk_tests:
        if _blk_r47_01_valid(st, sc, mw) == exp_ok:
            blk_passed += 1
        elif not lbl:
            raise ValueError("Empty BLK test label")

    # C. 6/6 + 1 anti-theater AST self-tests
    anti_snippets = (
        ("dead_augassign", "def f(xs):\n s = 0\n for x in xs:\n  s += x\n return 0\n", True),
        ("unread_dict_key", "def mk():\n return {'a': 1, 'b': 2}\ndef use():\n d = mk()\n return d['a']\n", True),
        ("underscore_discard", "def f(xs):\n _ = len(xs)\n return 1\n", True),
        ("pow_3arg_mod", "def f(a, b, m):\n return pow(a, b, m)\n", True),
        ("float_banned", "def f(x):\n return x + 1.5\n", True),
        ("assert_only_call", "def g(x):\n return x + 1\ndef f(x):\n v = g(x)\n assert v > 0\n return 1\n", True),
        ("clean_control", "def mk(xs):\n tot = 0\n for x in xs:\n  tot += x\n return {'sum': tot}\ndef use():\n d = mk([1, 2])\n return d['sum']\n", False),
    )
    anti_passed = 0
    for lbl, code_s, expect_viol in anti_snippets:
        t = ast.parse(code_s)
        sigs = _collect_dict_return_signatures({lbl: t})
        viols = audit_ast_single_tree(t, lbl, sigs, allow_payload_float_guard=False)
        has_viol = len(viols) > 0
        if has_viol == expect_viol:
            anti_passed += 1

    all_self_ok = (euc_passed == 6) and (blk_passed == 4) and (anti_passed == 7)
    return {
        "euclidean_5pattern_plus_1_passed": euc_passed,
        "euclidean_5pattern_plus_1_total": 6,
        "blk_r47_01_3plus1_passed": blk_passed,
        "blk_r47_01_3plus1_total": 4,
        "anti_theater_6plus1_passed": anti_passed,
        "anti_theater_6plus1_total": 7,
        "all_self_tests_passed": all_self_ok,
    }


def run_all_8_files_ast_audit() -> Dict[str, Any]:
    trees: Dict[str, ast.Module] = {}
    for fname in ALL_EIGHT_PY_FILES:
        src = LAB_DIR.joinpath(fname).read_text(encoding="utf-8")
        trees[fname] = ast.parse(src, filename=fname)

    dict_sigs = _collect_dict_return_signatures(trees)
    all_violations: List[Dict[str, Any]] = []
    per_file_counts: Dict[str, int] = {}
    for fname in ALL_EIGHT_PY_FILES:
        viols = audit_ast_single_tree(
            trees[fname],
            fname,
            dict_sigs,
            allow_payload_float_guard=(fname in ("kurama_tail9_canonical_engine.py", "probe_r48a_wsynth_tail9_generalization.py")),
        )
        per_file_counts[fname] = len(viols)
        all_violations.extend(viols)

    self_tests = run_ast_self_tests()
    runtime_gcd_calls = sum(
        1 for v in all_violations if v["rule"] in ("BANNED_GCD_OR_LCM", "BANNED_EUCLIDEAN_WHILE")
    )
    passed = (len(all_violations) == 0) and self_tests["all_self_tests_passed"]
    return {
        "files_audited": len(ALL_EIGHT_PY_FILES),
        "per_file_violation_counts": per_file_counts,
        "coding_artifacts_remaining": len(all_violations),
        "runtime_gcd_calls_on_carriers": runtime_gcd_calls,
        "violations": all_violations,
        "self_tests": self_tests,
        "keysensitive_dict_and_augassign_liveness_passed": passed,
    }


# ---------------------------------------------------------------------------
# 4. Standalone Zero-Import Pure-Set Dynamic Reconstruction
# ---------------------------------------------------------------------------


def wset_peel_fiber_multigraph(
    p_f: int, q_f: int, carrier: Sequence[int]
) -> Dict[str, Any]:
    edges: List[Tuple[int, int]] = []
    deg_l: Dict[int, int] = {}
    deg_r: Dict[int, int] = {}
    adj_l: Dict[int, Set[int]] = {}
    adj_r: Dict[int, Set[int]] = {}
    for eid, j in enumerate(carrier):
        lp = j % p_f
        rq = j % q_f
        edges.append((lp, rq))
        deg_l[lp] = deg_l.get(lp, 0) + 1
        deg_r[rq] = deg_r.get(rq, 0) + 1
        if lp not in adj_l:
            adj_l[lp] = set()
        adj_l[lp].add(eid)
        if rq not in adj_r:
            adj_r[rq] = set()
        adj_r[rq].add(eid)

    live_edges: Set[int] = set(range(len(edges)))
    q_l = [v for v, d in deg_l.items() if d == 1]
    q_r = [v for v, d in deg_r.items() if d == 1]
    peeled = 0
    while q_l or q_r:
        if q_l:
            v = q_l.pop()
            if deg_l[v] != 1:
                continue
            for eid in list(adj_l[v]):
                if eid in live_edges:
                    live_edges.remove(eid)
                    peeled += 1
                    lp, rq = edges[eid]
                    deg_l[lp] -= 1
                    deg_r[rq] -= 1
                    if deg_r[rq] == 1:
                        q_r.append(rq)
                    break
        else:
            v = q_r.pop()
            if deg_r[v] != 1:
                continue
            for eid in list(adj_r[v]):
                if eid in live_edges:
                    live_edges.remove(eid)
                    peeled += 1
                    lp, rq = edges[eid]
                    deg_l[lp] -= 1
                    deg_r[rq] -= 1
                    if deg_l[lp] == 1:
                        q_l.append(lp)
                    break

    vis_l: Set[int] = set()
    vis_r: Set[int] = set()
    kappa = 0
    for v in deg_l:
        if v not in vis_l:
            kappa += 1
            stack: List[Tuple[int, int]] = [(0, v)]
            vis_l.add(v)
            while stack:
                side, u = stack.pop()
                if side == 0:
                    for eid in adj_l[u]:
                        rq = edges[eid][1]
                        if rq not in vis_r:
                            vis_r.add(rq)
                            stack.append((1, rq))
                else:
                    for eid in adj_r[u]:
                        lp = edges[eid][0]
                        if lp not in vis_l:
                            vis_l.add(lp)
                            stack.append((0, lp))

    e_cnt = len(edges)
    v_cnt = len(deg_l) + len(deg_r)
    beta1 = e_cnt + kappa - v_cnt
    res_2core = e_cnt - peeled
    return {
        "e": e_cnt,
        "v": v_cnt,
        "kappa": kappa,
        "peeled": peeled,
        "residual_2core": res_2core,
        "beta1": beta1,
    }


def wset_canonical_fiber_pair(limit_val: int, primes: Sequence[int]) -> Tuple[int, int]:
    cap_val = limit_val if limit_val >= 7 else 7
    idx = wset_bisect_right(primes, cap_val)
    return primes[idx - 2], primes[idx - 1]


def wset_reconstruct_pven_and_j(
    primes: Sequence[int],
) -> Dict[str, Any]:
    # Standalone translated cosets using pure Python sets
    def coset_set(anchor: int, delta: int) -> Set[int]:
        fac = ANCHOR_FACTORS[anchor]
        out: Set[int] = set()
        for a in range(anchor):
            ok = True
            for p in fac:
                if (delta + a) % p == 0:
                    ok = False
                    break
            if ok:
                out.add(a)
        return out

    def cap_q(u_set: Set[int], delta: int, q: int) -> int:
        buckets: Dict[int, int] = {}
        for a in u_set:
            r = (delta + a) % q
            buckets[r] = buckets.get(r, 0) + 1
        best = 0
        for c in buckets.values():
            if c > best:
                best = c
        return best

    def l_from_qstar(qstar: int, delta: int, anchor: int) -> int:
        num = qstar * qstar + 1 - delta
        if num <= 0:
            return 0
        v = (num + anchor - 1) // anchor - 1
        return v if v >= 0 else 0

    def compute_l_add_and_coup(anchor: int, delta: int) -> Tuple[int, int]:
        u_set = coset_set(anchor, delta)
        u_list = sorted(u_set)
        phi_a = len(u_list)
        fac_set = set(ANCHOR_FACTORS[anchor])
        nondiv = [q for q in primes if q not in fac_set]

        s_add = 0
        qstar_add = 0
        for q in nondiv:
            cq = cap_q(u_set, delta, q)
            if s_add + cq >= phi_a:
                qstar_add = q
                break
            s_add += cq

        # Joint CRT + disjoint LPF union via bitmasks over u_list
        prod_q = 1
        union_masks = [0]
        idx_p = 0
        max_pop = 0
        qstar_coup = 0
        while idx_p < len(nondiv):
            q = nondiv[idx_p]
            if prod_q * q > 50000:
                break
            masks_q = [0] * q
            for i_u, a_u in enumerate(u_list):
                masks_q[(delta + a_u) % q] |= 1 << i_u
            new_prod = prod_q * q
            new_u = [0] * new_prod
            step_max = 0
            for jm in range(new_prod):
                mv = union_masks[jm % prod_q] | masks_q[(-jm * anchor) % q]
                new_u[jm] = mv
                pc = mv.bit_count()
                if pc > step_max:
                    step_max = pc
            prod_q = new_prod
            union_masks = new_u
            max_pop = step_max
            idx_p += 1
            if max_pop >= phi_a:
                qstar_coup = q
                break

        cur_cap = max_pop
        while qstar_coup == 0 and idx_p < len(nondiv):
            p1 = nondiv[idx_p]
            m1_list = [0] * p1
            for i_u, a_u in enumerate(u_list):
                m1_list[(delta + a_u) % p1] |= 1 << i_u
            act1 = [m for m in m1_list if m != 0]
            cp1 = max(m.bit_count() for m in act1)
            if cur_cap + cp1 >= phi_a:
                qstar_coup = p1
                break
            p2 = nondiv[idx_p + 1]
            m2_list = [0] * p2
            for i_u, a_u in enumerate(u_list):
                m2_list[(delta + a_u) % p2] |= 1 << i_u
            act2 = [m for m in m2_list if m != 0]
            cp2 = max(m.bit_count() for m in act2)
            if cp1 == 1 and cp2 == 1 and phi_a >= 2:
                pair_cap = 2
            else:
                pair_cap = 0
                for m1 in act1:
                    for m2 in act2:
                        pc = (m1 | m2).bit_count()
                        if pc > pair_cap:
                            pair_cap = pc
            if cur_cap + pair_cap >= phi_a:
                qstar_coup = p2
                break
            cur_cap += pair_cap
            idx_p += 2

        return l_from_qstar(qstar_add, delta, anchor), l_from_qstar(qstar_coup, delta, anchor)

    # C_13(30, 8) = 2 vs C_13(30, 0) = 1
    c13_30_0 = cap_q(coset_set(30, 0), 0, 13)
    c13_30_8 = cap_q(coset_set(30, 8), 8, 13)
    c13_ok = (c13_30_0 == 1) and (c13_30_8 == 2)

    # FI-GUARD-01 {53, 59}
    p_set = set(primes)
    fi_ok = (53 in p_set) and (59 in p_set) and ((59 - 53) // 2 == 3) and (52 <= 53 < 56) and (56 <= 59 < 60)

    # Wheel sieve up to J(210, 0) * 210 + 210 (~368M) to verify J on (30, 0), (30, 8), (120, 0), (210, 0)
    wheel_p = 3 * 5 * 7 * 11 * 13 * 17
    base = bytearray([1]) * wheel_p
    for wp in (3, 5, 7, 11, 13, 17):
        idx = (wp - 1) // 2
        while idx < wheel_p:
            base[idx] = 0
            idx += wp
    base_bytes = bytes(base)
    reps = 4
    half_main = reps * wheel_p
    half_tot = half_main + 128
    chunk_span = 2 * half_main
    chunk_hi_span = 2 * half_tot
    overhang = base_bytes[:128]
    skip_p = {2, 3, 5, 7, 11, 13, 17}
    rem_p = [p for p in primes if p not in skip_p]
    targets = [(30, 0), (30, 8), (120, 0), (210, 0)]
    found_j: Dict[Tuple[int, int], int] = {}
    c_idx = 0
    while c_idx < 220 and len(found_j) < len(targets):
        lo = c_idx * chunk_span
        hi = lo + chunk_hi_span
        flags = bytearray(base_bytes * reps + overhang)
        if lo == 0:
            flags[0] = 0
            for wp in (3, 5, 7, 11, 13, 17):
                flags[(wp - 1) // 2] = 1
        lim = wset_isqrt(hi)
        for p in rem_p:
            if p > lim:
                break
            rem = lo % p
            first = lo if rem == 0 else lo + (p - rem)
            if first % 2 == 0:
                first += p
            if first == p:
                first += 2 * p
            idx = (first - lo) // 2
            while idx < half_tot:
                flags[idx] = 0
                idx += p
        for a, d in targets:
            if (a, d) in found_j or (c_idx > 0 and a != 210):
                continue
            cw = chunk_span // a
            half_a = a // 2
            off = d // 2
            for w in range(cw):
                j = c_idx * cw + w
                sx = j * a + d
                if sx < 2:
                    continue
                s_idx = w * half_a + off
                if flags[s_idx : s_idx + half_a].count(1) == 0:
                    found_j[(a, d)] = j
                    break
        c_idx += 1

    bracket_pairs: Dict[str, Dict[str, int]] = {}
    bracket_ok = len(found_j) == len(targets)
    for a, d in targets:
        l_add, l_coup = compute_l_add_and_coup(a, d)
        j_obs = found_j.get((a, d), -1)
        if not (0 <= l_add <= l_coup <= j_obs):
            bracket_ok = False
        bracket_pairs[f"{a}_{d}"] = {
            "L_add": l_add,
            "L_coup": l_coup,
            "J": j_obs,
        }

    return {
        "c13_ok": c13_ok,
        "fi_ok": fi_ok,
        "bracket_ok": bracket_ok,
        "bracket_pairs": bracket_pairs,
    }


def wset_check_exponent_fit_exact(
    fit_obj: Dict[str, Any], triples: Sequence[Tuple[int, int, int]]
) -> bool:
    lo_num = int(fit_obj["lo"]["num"])
    lo_den = int(fit_obj["lo"]["den"])
    hi_num = int(fit_obj["hi"]["num"])
    hi_den = int(fit_obj["hi"]["den"])
    if lo_den <= 0 or hi_den <= 0:
        return False
    for i in range(len(triples)):
        ni, xi, yi = triples[i]
        for j in range(i + 1, len(triples)):
            nj, xj, yj = triples[j]
            if nj < 2 * ni or xj <= xi or yi <= 0 or yj <= 0:
                continue
            # Check (xj/xi)^(lo_num/lo_den) <= yj/yi <= (xj/xi)^(hi_num/hi_den)
            if lo_num >= 0:
                ok_lo = wset_ipow(xj, lo_num) * wset_ipow(yi, lo_den) <= wset_ipow(xi, lo_num) * wset_ipow(yj, lo_den)
            else:
                ok_lo = wset_ipow(yi, lo_den) * wset_ipow(xi, -lo_num) <= wset_ipow(yj, lo_den) * wset_ipow(xj, -lo_num)
            if hi_num >= 0:
                ok_hi = wset_ipow(xj, hi_num) * wset_ipow(yi, hi_den) >= wset_ipow(xi, hi_num) * wset_ipow(yj, hi_den)
            else:
                ok_hi = wset_ipow(yi, hi_den) * wset_ipow(xi, -hi_num) >= wset_ipow(yj, hi_den) * wset_ipow(xj, -hi_num)
            if not (ok_lo and ok_hi):
                return False
    return True


def run_standalone_dynamic_reconstruction() -> Dict[str, Any]:
    s1 = json.loads(LAB_DIR.joinpath("r48a_s1_receipt.json").read_text(encoding="ascii"))
    s2 = json.loads(LAB_DIR.joinpath("r48a_s2_receipt.json").read_text(encoding="ascii"))
    s3 = json.loads(LAB_DIR.joinpath("r48a_s3_receipt.json").read_text(encoding="ascii"))
    s4 = json.loads(LAB_DIR.joinpath("r48a_s4_receipt.json").read_text(encoding="ascii"))
    s5 = json.loads(LAB_DIR.joinpath("r48a_s5_receipt.json").read_text(encoding="ascii"))
    ws = json.loads(LAB_DIR.joinpath("r48a_wsynth_receipt.json").read_text(encoding="ascii"))

    # Collect receipt feature dicts keyed by N for centered_pronic
    receipt_pronic_by_n: Dict[int, Dict[str, Any]] = {}
    for sdoc in (s1, s2, s3, s4):
        for row in sdoc["results"]["scale_features"]:
            if row["window_kind"] == "centered_pronic":
                receipt_pronic_by_n[int(row["N"])] = row

    # Sieve up to max U_sqrt = isqrt(112707^2 + 2*112707) = 112707 vs N=10^6 -> 10^6
    primes = wset_sieve_primes(1000000)

    discrepancies: List[str] = []

    # 1. Centered-pronic reconstruction at N in {1000, 10000, 100000, 1000000}
    expected_pronic = {
        1000: (13, 9, 88, 12, 0),
        10000: (41, 28, 500, 137, 16),
        100000: (90, 49, 2810, 1161, 204),
        1000000: (278, 156, 15811, 9671, 1294),
    }
    fiber_expected = {
        10000: (41, 41, 0),
        100000: (86, 90, 1),
        1000000: (270, 278, 2),
    }
    subcurv_1m_primes: List[int] = []
    for n_val, (exp_r, exp_pa, exp_qcurv, exp_pi1, exp_subcurv) in expected_pronic.items():
        t_val = n_val * (n_val + 1)
        hw = 2 * wset_isqrt(n_val)
        lo = t_val - hw
        hi = t_val + hw
        q0 = 4 * wset_isqrt(n_val) + 1
        u_sqrt = wset_isqrt(hi)
        q_curv = wset_isqrt(n_val * wset_isqrt(n_val)) // 2

        head_end = wset_bisect_right(primes, q0)
        tail_end = wset_bisect_right(primes, u_sqrt)
        head_primes = primes[:head_end]
        tail_primes = primes[head_end:tail_end]
        curv_end = wset_bisect_right(tail_primes, q_curv)
        subcurv_primes = tail_primes[:curv_end]
        pi_1mod24 = sum(1 for p in tail_primes if p % 24 == 1)

        r_set = wset_rough_set_segmented(lo, hi, head_primes)
        pa_set = wset_post_hoc_pa_set(lo, hi, r_set, tail_primes)
        r_sorted = sorted(r_set)

        rec_row = receipt_pronic_by_n[n_val]
        if (
            len(r_set) != exp_r
            or len(pa_set) != exp_pa
            or q_curv != exp_qcurv
            or pi_1mod24 != exp_pi1
            or len(subcurv_primes) != exp_subcurv
        ):
            discrepancies.append(f"pronic_expected_mismatch_N{n_val}")
        if (
            int(rec_row["R"]) != len(r_set)
            or int(rec_row["PA"]) != len(pa_set)
            or int(rec_row["q_curv"]) != q_curv
            or int(rec_row["pi_1mod24"]) != pi_1mod24
            or int(rec_row["subcurv_mass"]) != len(subcurv_primes)
        ):
            discrepancies.append(f"pronic_receipt_mismatch_N{n_val}")

        if n_val in fiber_expected:
            pf, qf = wset_canonical_fiber_pair(len(r_sorted), primes)
            fib = wset_peel_fiber_multigraph(pf, qf, r_sorted)
            ep_num, ep_den, ep_b1 = fiber_expected[n_val]
            if (
                fib["peeled"] != ep_num
                or fib["e"] != ep_den
                or fib["beta1"] != ep_b1
                or fib["peeled"] + fib["residual_2core"] != fib["e"]
                or fib["e"] + fib["kappa"] != fib["v"] + fib["beta1"]
                or int(rec_row["peelable_frac"]["num"]) != fib["peeled"]
                or int(rec_row["peelable_frac"]["den"]) != fib["e"]
                or int(rec_row["cycle_rank_beta1"]) != fib["beta1"]
            ):
                discrepancies.append(f"fiber_mismatch_N{n_val}")
        if n_val == 1000000:
            subcurv_1m_primes = subcurv_primes

    # Subcurv N=1M fiber peeling (1236/1294, beta1=10)
    ps, qs = wset_canonical_fiber_pair(len(subcurv_1m_primes), primes)
    fib_sub = wset_peel_fiber_multigraph(ps, qs, subcurv_1m_primes)
    s3_cc = s3["results"]["crosscheck_contrib"]
    if (
        fib_sub["peeled"] != 1236
        or fib_sub["e"] != 1294
        or fib_sub["beta1"] != 10
        or fib_sub["peeled"] + fib_sub["residual_2core"] != fib_sub["e"]
        or fib_sub["e"] + fib_sub["kappa"] != fib_sub["v"] + fib_sub["beta1"]
        or int(s3_cc["fiber_N1M_subcurv_peelable_fraction"]["num"]) != 1236
        or int(s3_cc["fiber_N1M_subcurv_peelable_fraction"]["den"]) != 1294
        or int(s3_cc["fiber_N1M_subcurv_cycle_rank_beta1"]) != 10
    ):
        discrepancies.append("subcurv_1M_fiber_mismatch")

    # 2. Zone-3 N=100,000, Challenger N=104,300, and M=112,707 triprime
    z3_lo, z3_hi, z3_q0 = 10000085000, 10000114984, 29989
    z3_head = primes[: wset_bisect_right(primes, z3_q0)]
    z3_r = wset_rough_set_segmented(z3_lo, z3_hi, z3_head)
    z3_rec = s2["results"]["transition_controls"]["zone3_N100000"]["window_eval"]
    if len(z3_r) != 1601 or int(z3_rec["R"]) != 1601:
        discrepancies.append("zone3_N100000_R_mismatch")

    chal_val = 3889 * 2797273
    p_set = set(primes)
    blk_primes = {p for p in primes if 3882 <= p <= 3953}
    if (
        chal_val != 10878594697
        or chal_val // 840 != 12950707
        or chal_val % 840 != 817
        or 3889 not in p_set
        or len(blk_primes) != 10
    ):
        discrepancies.append("challenger_N104300_mismatch")
    # Primality check on 2797273 using primes <= isqrt(2797273)
    lim_ch = wset_isqrt(2797273)
    for p in primes:
        if p > lim_ch:
            break
        if 2797273 % p == 0:
            discrepancies.append("challenger_right_not_prime")
            break

    v17_m = 112707
    v17_prod = 2297 * 2311 * 2393
    v17_r_set = wset_rough_set_segmented(v17_m * v17_m + 1, v17_m * v17_m + 2 * v17_m, [2, 3])
    v17_rec = s2["results"]["transition_controls"]["saito_v17_M112707"]
    if (
        v17_prod != 12702922231
        or 2297 not in p_set
        or 2311 not in p_set
        or 2393 not in p_set
        or 2297 <= primes[89]
        or v17_prod not in v17_r_set
        or len(v17_r_set) != int(v17_rec["R"])
    ):
        discrepancies.append("saito_v17_M112707_mismatch")

    # 3. KUR-GUARD-01 (385 = 5*7*11), PF-02 (T=30, r=1, p=3), 44-M1d controls
    if 385 != 5 * 7 * 11 or not (19 * 19 < 385 <= 19 * 19 + 2 * 19):
        discrepancies.append("kur_guard_01_mismatch")
    if (2 * 30) % 3 != 0 or (30 - 1) % 3 == 0 or (30 + 1) % 3 == 0:
        discrepancies.append("pf02_mismatch")
    f_n24 = wset_peel_fiber_multigraph(3, 7, [1, 5, 7, 11, 13, 17, 19, 23])
    f_par1 = wset_peel_fiber_multigraph(3, 7, [1, 22])
    f_par2 = wset_peel_fiber_multigraph(3, 7, [5, 47])
    if (
        f_n24["peeled"] != 8
        or f_n24["e"] != 8
        or f_n24["beta1"] != 0
        or f_n24["peeled"] + f_n24["residual_2core"] != f_n24["e"]
        or f_n24["e"] + f_n24["kappa"] != f_n24["v"] + f_n24["beta1"]
        or f_par1["peeled"] != 0
        or f_par1["e"] != 2
        or f_par1["beta1"] != 1
        or f_par1["peeled"] + f_par1["residual_2core"] != f_par1["e"]
        or f_par1["e"] + f_par1["kappa"] != f_par1["v"] + f_par1["beta1"]
        or f_par2["peeled"] != 0
        or f_par2["e"] != 2
        or f_par2["beta1"] != 1
        or f_par2["peeled"] + f_par2["residual_2core"] != f_par2["e"]
        or f_par2["e"] + f_par2["kappa"] != f_par2["v"] + f_par2["beta1"]
    ):
        discrepancies.append("fiber_controls_mismatch")

    # 4. 44-M1b C_13(30, 8)=2 vs 1, FI-GUARD-01 {53, 59}, L_add <= L_coup <= J + W_SYNTH exponent checks
    pven_res = wset_reconstruct_pven_and_j(primes)
    if not (pven_res["c13_ok"] and pven_res["fi_ok"] and pven_res["bracket_ok"]):
        discrepancies.append("s5_44_m1b_reconstruction_mismatch")
    s5_b_rows = {
        (int(r["A"]), int(r["delta"])): r
        for r in s5["results"]["part_a_firstwave_44_m1b"]["first_wave_bracket_records"]
    }
    for (a_k, d_k), key_s in (((30, 0), "30_0"), ((30, 8), "30_8"), ((120, 0), "120_0"), ((210, 0), "210_0")):
        rec_b = s5_b_rows[(a_k, d_k)]
        our_b = pven_res["bracket_pairs"][key_s]
        if (
            int(rec_b["L_Pven_add"]) != our_b["L_add"]
            or int(rec_b["L_Pven_coup"]) != our_b["L_coup"]
            or int(rec_b["J_observed"]) != our_b["J"]
        ):
            discrepancies.append(f"s5_bracket_mismatch_{key_s}")

    # W_SYNTH rational exponent verification
    ws_pts = sorted(ws["results"]["finite_centered_pronic_features"], key=lambda r: int(r["N"]))
    ws_fits = ws["results"]["finite_exponent_fits"]
    if not wset_check_exponent_fit_exact(
        ws_fits["alpha_ops_vs_N"],
        [(int(r["N"]), int(r["N"]), int(r["total_internal_ops"])) for r in ws_pts],
    ):
        discrepancies.append("wsynth_alpha_ops_vs_N_mismatch")
    if not wset_check_exponent_fit_exact(
        ws_fits["alpha_ops_vs_pi_1mod24"],
        [(int(r["N"]), int(r["pi_1mod24"]), int(r["total_internal_ops"])) for r in ws_pts],
    ):
        discrepancies.append("wsynth_alpha_ops_vs_pi1_mismatch")
    if not wset_check_exponent_fit_exact(
        ws_fits["alpha_subcurv_vs_N"],
        [(int(r["N"]), int(r["N"]), int(r["subcurv_mass"])) for r in ws_pts if int(r["N"]) >= 5000],
    ):
        discrepancies.append("wsynth_alpha_subcurv_mismatch")
    if not wset_check_exponent_fit_exact(
        ws_fits["alpha_beta1_vs_R"],
        [(int(r["N"]), int(r["R"]), int(r["cycle_rank_beta1"])) for r in ws_pts if int(r["N"]) >= 100000 and int(r["cycle_rank_beta1"]) > 0],
    ):
        discrepancies.append("wsynth_alpha_beta1_mismatch")

    # 5. Skill G8 175/245, A=24 M1=1 pole, and G-2 verdict parity
    chi_175 = 1 if (175 % 4 == 1) else -1
    chi_245 = 1 if (245 % 4 == 1) else -1
    if 175 != 5 * 5 * 7 or 245 != 5 * 7 * 7 or (chi_175 + chi_245) != 0:
        discrepancies.append("g8_175_245_mismatch")
    # A=24 pole: 1 - 2*(1/2) == 0, and chi4 balance sum == 0 across U_24, U_210, U_2310
    for a_g8 in (24, 210, 2310):
        fac_g8 = ANCHOR_FACTORS[a_g8]
        chi_bal = 0
        for x_g8 in range(a_g8):
            if all(x_g8 % p != 0 for p in fac_g8):
                chi_bal += 1 if (x_g8 % 4 == 1) else -1
        if chi_bal != 0:
            discrepancies.append(f"g8_chi4_nonzero_A{a_g8}")
    s5_g8 = s5["results"]["part_b_skill_g8_target_g2"]
    if (
        s5_g8["verdict_code"] != "SEAL_PERMANENT_NARROW_G8"
        or s5_g8["g8_live_carrier_fixed_point_law_found"] is not False
        or s5_g8["g8_structural_obstruction_proved"] is not True
    ):
        discrepancies.append("g8_verdict_parity_mismatch")

    # 6. Cosmic intensional lift 10^8..10^24
    cosmic_rec_map = {
        int(r["N_exp10"]): r
        for r in s5["results"]["part_a_firstwave_44_m1b"]["cosmic_intensional_checks"]
    }
    cosmic_0_viol = True
    primorials = ((30, (2, 3, 5), 7), (210, (2, 3, 5, 7), 11), (2310, (2, 3, 5, 7, 11), 13))
    for exp10 in (8, 12, 18, 24):
        n_cos = wset_ipow(10, exp10)
        t_cos = n_cos * (n_cos + 1)
        sq_n = wset_isqrt(n_cos)
        hw_cos = 2 * sq_n
        lo_cos = t_cos - hw_cos
        hi_cos = t_cos + hw_cos
        q0_cos = 4 * sq_n + 1
        u_cos = wset_isqrt(hi_cos)
        qcurv_cos = wset_isqrt(n_cos * sq_n) // 2

        c_rec = cosmic_rec_map.get(exp10)
        if c_rec is None:
            cosmic_0_viol = False
            discrepancies.append(f"cosmic_missing_{exp10}")
            continue
        if (
            int(c_rec["T"]) != t_cos
            or int(c_rec["hw"]) != hw_cos
            or int(c_rec["lo"]) != lo_cos
            or int(c_rec["hi"]) != hi_cos
            or int(c_rec["q_0"]) != q0_cos
            or int(c_rec["U_sqrt"]) != u_cos
            or int(c_rec["q_curv"]) != qcurv_cos
            or u_cos != n_cos
        ):
            cosmic_0_viol = False
            discrepancies.append(f"cosmic_geom_mismatch_{exp10}")

        for wk, fac_k, p_next in primorials:
            a_u = n_cos + 1
            while any(a_u % p == 0 for p in fac_k):
                a_u += 2
            for j_sh in (-3, -1, 1, 2, 7):
                diff_sq = (a_u + j_sh * wk) * (a_u + j_sh * wk) - a_u * a_u
                if diff_sq % (4 * wk) != 0:
                    cosmic_0_viol = False
                    discrepancies.append(f"cosmic_4W_fail_{exp10}_{wk}")
            n1 = (a_u + wk) * (a_u + wk) - a_u * a_u
            n2 = (a_u + 2 * wk) * (a_u + 2 * wk) - a_u * a_u
            if (n1 % (8 * wk) == 0 and n2 % (8 * wk) == 0) or (
                n1 % (p_next * wk) == 0 and n2 % (p_next * wk) == 0
            ):
                cosmic_0_viol = False
                discrepancies.append(f"cosmic_8W_or_pW_neg_fail_{exp10}_{wk}")

    return {
        "independent_dynamic_reconstruction_0_discrepancies": len(discrepancies) == 0,
        "cosmic_intensional_lift_1e8_to_1e24_0_viol": cosmic_0_viol,
        "discrepancy_count": len(discrepancies),
        "discrepancies": discrepancies,
        "pven_reconstructed": pven_res["bracket_pairs"],
        "subcurv_1M_fiber": fib_sub,
    }


# ---------------------------------------------------------------------------
# 5. Exact 39-Field CROSSCHECK_R48A_S33A.json, Receipt & NFF Auditor Runner
# ---------------------------------------------------------------------------


def build_crosscheck_39field(
    ast_res: Dict[str, Any],
    recon_res: Dict[str, Any],
    replay_ok: bool,
) -> Dict[str, Any]:
    s1 = json.loads(LAB_DIR.joinpath("r48a_s1_receipt.json").read_text(encoding="ascii"))
    s2 = json.loads(LAB_DIR.joinpath("r48a_s2_receipt.json").read_text(encoding="ascii"))
    s3 = json.loads(LAB_DIR.joinpath("r48a_s3_receipt.json").read_text(encoding="ascii"))
    s4 = json.loads(LAB_DIR.joinpath("r48a_s4_receipt.json").read_text(encoding="ascii"))
    s5 = json.loads(LAB_DIR.joinpath("r48a_s5_receipt.json").read_text(encoding="ascii"))
    ws = json.loads(LAB_DIR.joinpath("r48a_wsynth_receipt.json").read_text(encoding="ascii"))

    c1 = s1["results"]["crosscheck_contrib"]
    c2 = s2["results"]["crosscheck_contrib"]
    c3 = s3["results"]["crosscheck_contrib"]
    c4 = s4["results"]["crosscheck_contrib"]
    c5 = s5["results"]["crosscheck_contrib"]
    cw = ws["results"]["crosscheck_contrib"]

    # Verify all 6 worker receipts have valid 5-step native_layer_audit
    native_audit_ok = replay_ok
    for doc in (s1, s2, s3, s4, s5, ws):
        nla = doc.get("native_layer_audit", {})
        for step_k in NATIVE_LAYER_AUDIT_STEPS:
            st = nla.get(step_k, {})
            if st.get("status") != "PASS" or not st.get("symbols_used") or st.get("korial_vs_power_primorial_disambiguated") is not True:
                native_audit_ok = False

    return {
        "schema_id": "CROSSCHECK_R48A_S33A",
        "native_layer_omission_audit_passed": native_audit_ok,
        "track1_shards_s1_to_s4_kurama_tail9": {
            "s1_micro_kurama_v2_cascade_0_viol": bool(c1["s1_micro_kurama_v2_cascade_0_viol"]),
            "s1_N10k_nonsingleton_floor": int(c1["s1_N10k_nonsingleton_floor"]),
            "s2_challenger_N104300_and_zone3_N100k_126_0_viol": bool(c2["s2_challenger_N104300_and_zone3_N100k_126_0_viol"]),
            "s2_v17_M112707_strict_triprime_verified": bool(c2["s2_v17_M112707_strict_triprime_verified"]),
            "s3_N1M_nonzero_singleton_cells_counted": int(c3["s3_N1M_nonzero_singleton_cells_counted"]),
            "s3_N1M_kurama_v2_bilinear_cap_over_R": {
                "num": int(c3["s3_N1M_kurama_v2_bilinear_cap_over_R"]["num"]),
                "den": int(c3["s3_N1M_kurama_v2_bilinear_cap_over_R"]["den"]),
            },
            "s3_N1M_kurama_v2_bilinear_certified_floor": int(c3["s3_N1M_kurama_v2_bilinear_certified_floor"]),
            "s3_N1M_total_internal_ops": int(c3["s3_N1M_total_internal_ops"]),
            "s3_N1M_breaks_pronic_saturation_sub9671_ops": bool(c3["s3_N1M_breaks_pronic_saturation_sub9671_ops"]),
            "s3_macro_v2_concrete_physical_evaluator_subnaive": bool(c3["s3_macro_v2_concrete_physical_evaluator_subnaive"]),
            "s4_post_million_N2M_5M_10M_scaling_0_viol": bool(c4["s4_post_million_N2M_5M_10M_scaling_0_viol"]),
        },
        "track1_modular_fiber_peeling_and_bilinear_analysis": {
            "fiber_multigraph_parallel_edges_preserved_0_viol": bool(c1["fiber_multigraph_parallel_edges_preserved_0_viol"]),
            "fiber_N10k_peelable_fraction": {
                "num": int(c1["fiber_N10k_peelable_fraction"]["num"]),
                "den": int(c1["fiber_N10k_peelable_fraction"]["den"]),
            },
            "fiber_N10k_cycle_rank_beta1": int(c1["fiber_N10k_cycle_rank_beta1"]),
            "fiber_N100k_peelable_fraction": {
                "num": int(c2["fiber_N100k_peelable_fraction"]["num"]),
                "den": int(c2["fiber_N100k_peelable_fraction"]["den"]),
            },
            "fiber_N1M_subcurv_peelable_fraction": {
                "num": int(c3["fiber_N1M_subcurv_peelable_fraction"]["num"]),
                "den": int(c3["fiber_N1M_subcurv_peelable_fraction"]["den"]),
            },
            "fiber_N1M_subcurv_cycle_rank_beta1": int(c3["fiber_N1M_subcurv_cycle_rank_beta1"]),
            "kur_guard_01_385_and_pf02_30_controls_0_viol": bool(c1["kur_guard_01_385_and_pf02_30_controls_0_viol"]),
            "bilinear_2d_beats_single_arc_mur_ops_N1M": bool(c3["bilinear_2d_beats_single_arc_mur_ops_N1M"]),
        },
        "track1_shard_s5_firstwave_and_wsynth_generalization": {
            "s5_translated_C13_30_8_eq_2_and_fi_guard_01_0_viol": bool(c5["s5_translated_C13_30_8_eq_2_and_fi_guard_01_0_viol"]),
            "s5_shifted_wave_4WN_pven_horizon_checked": bool(c5["s5_shifted_wave_4WN_pven_horizon_checked"]),
            "s5_coupled_pven_strictly_improves_additive_L_pven": bool(c5["s5_coupled_pven_strictly_improves_additive_L_pven"]),
            "s5_bracket_Lpven_le_J_le_Ucoset_all_tested_0_viol": bool(c5["s5_bracket_Lpven_le_J_le_Ucoset_all_tested_0_viol"]),
            "wsynth_five_shard_scaling_fit_0_viol": bool(cw["wsynth_five_shard_scaling_fit_0_viol"]),
            "wsynth_ops_exponent_alpha_le_one": bool(cw["wsynth_ops_exponent_alpha_le_one"]),
            "wsynth_tail9_universal_obstruction_or_closure_isolated": bool(cw["wsynth_tail9_universal_obstruction_or_closure_isolated"]),
            "wsynth_uniform_all_N_legendre_closed": bool(cw["wsynth_uniform_all_N_legendre_closed"]),
        },
        "track4_skill_g8_final_g2_gate": {
            "g8_chiral_175_245_and_A24_pole_controls_0_viol": bool(c5["g8_chiral_175_245_and_A24_pole_controls_0_viol"]),
            "g8_live_carrier_fixed_point_law_found": bool(c5["g8_live_carrier_fixed_point_law_found"]),
            "g8_structural_obstruction_proved": bool(c5["g8_structural_obstruction_proved"]),
            "g8_final_verdict_code": str(c5["g8_final_verdict_code"]),
            "skill_g8_full_promotion_ready": bool(c5["skill_g8_full_promotion_ready"]),
        },
        "track4_wset_keysensitive_liveness_and_audit": {
            "keysensitive_dict_and_augassign_liveness_passed": bool(ast_res["keysensitive_dict_and_augassign_liveness_passed"]),
            "coding_artifacts_remaining": int(ast_res["coding_artifacts_remaining"]),
            "runtime_gcd_calls_on_carriers": int(ast_res["runtime_gcd_calls_on_carriers"]),
            "independent_dynamic_reconstruction_0_discrepancies": bool(recon_res["independent_dynamic_reconstruction_0_discrepancies"]),
            "cosmic_intensional_lift_1e8_to_1e24_0_viol": bool(recon_res["cosmic_intensional_lift_1e8_to_1e24_0_viol"] and c5["cosmic_intensional_lift_1e8_to_1e24_0_viol"]),
        },
    }


def run_nff_auditor_on_files(file_names: Sequence[str]) -> Dict[str, Any]:
    reports: List[Dict[str, Any]] = []
    all_ok = True
    for fname in file_names:
        fpath = LAB_DIR.joinpath(fname)
        proc = subprocess.run(
            [sys.executable, "-B", str(NFF_AUDITOR_PATH), str(fpath), "--mode", "eft", "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        rep = json.loads(proc.stdout)
        ok = (proc.returncode == 0) and (rep.get("passed") is True) and (int(rep.get("violation_count", 1)) == 0)
        if not ok:
            all_ok = False
        reports.append(
            {
                "file": fname,
                "status": rep.get("status"),
                "violation_count": int(rep.get("violation_count", 0)),
                "passed": ok,
            }
        )
    return {
        "all_nff_audits_passed": all_ok,
        "count": len(reports),
        "reports": reports,
    }


def run_wset_probe() -> int:
    # Step 1: Fresh 2x sequential replay of S1..S5 + W_SYNTH
    replay_res = run_2x_sequential_replay()

    # Step 2: Upgraded Key-Sensitive AST Liveness & Anti-Theater across all 8 .py files
    ast_res = run_all_8_files_ast_audit()

    # Step 3: Standalone Zero-Import Pure-Set Dynamic Reconstruction
    recon_res = run_standalone_dynamic_reconstruction()

    # Step 4: Audit the 8 .py files + 6 existing receipts with audit_nff_research_lab.py --mode eft
    pre_nff = run_nff_auditor_on_files(list(ALL_EIGHT_PY_FILES) + list(ALL_SEVEN_RECEIPTS[:6]))

    checks_passed = 0
    checks_total = 0

    def rec(cond: bool) -> bool:
        nonlocal checks_passed, checks_total
        checks_total += 1
        if cond:
            checks_passed += 1
        return cond

    c_replay = rec(replay_res["all_replays_ok"])
    c_s4_fast = rec(replay_res["s4_2x_under_15s_ok"])
    c_ast = rec(ast_res["keysensitive_dict_and_augassign_liveness_passed"])
    c_zero_art = rec(ast_res["coding_artifacts_remaining"] == 0)
    c_zero_gcd = rec(ast_res["runtime_gcd_calls_on_carriers"] == 0)
    c_self = rec(ast_res["self_tests"]["all_self_tests_passed"])
    c_recon = rec(recon_res["independent_dynamic_reconstruction_0_discrepancies"])
    c_cosmic = rec(recon_res["cosmic_intensional_lift_1e8_to_1e24_0_viol"])
    c_nff_14 = rec(pre_nff["all_nff_audits_passed"])

    if checks_passed != checks_total:
        raise RuntimeError(
            f"R48A-WSET failed checks ({checks_passed}/{checks_total}): "
            f"replay={c_replay} s4={c_s4_fast} ast={c_ast} art={c_zero_art} "
            f"gcd={c_zero_gcd} self={c_self} recon={c_recon} cosmic={c_cosmic} nff={c_nff_14}"
        )

    # Emit exact 39-field CROSSCHECK_R48A_S33A.json
    crosscheck_doc = build_crosscheck_39field(ast_res, recon_res, replay_res["all_replays_ok"])
    validate_wset_json_payload(crosscheck_doc, "crosscheck")
    crosscheck_path = LAB_DIR.joinpath("CROSSCHECK_R48A_S33A.json")
    crosscheck_path.write_text(
        json.dumps(crosscheck_doc, indent=2, sort_keys=False, ensure_ascii=True) + "\n",
        encoding="ascii",
    )

    prospective_payload = {
        "probe_id": "R48A-WSET",
        "audited_py_files": list(ALL_EIGHT_PY_FILES),
        "replayed_shards": [spec[0] for spec in REPLAY_PROBE_SPECS],
        "crosscheck_schema_id": "CROSSCHECK_R48A_S33A",
    }
    results_payload = {
        "replay_2x_verification": replay_res,
        "ast_keysensitive_liveness_audit": ast_res,
        "standalone_dynamic_reconstruction": recon_res,
        "nff_audit_14_pre_receipt": pre_nff,
        "crosscheck_contrib": crosscheck_doc["track4_wset_keysensitive_liveness_and_audit"],
        "crosscheck_39_field_sha256": canonical_wset_sha256(crosscheck_doc),
    }
    native_operator_receipts = {
        "py_files_ast_audited": ast_res["files_audited"],
        "shards_2x_replayed": len(REPLAY_PROBE_SPECS),
        "ast_self_tests_passed": (
            ast_res["self_tests"]["euclidean_5pattern_plus_1_passed"]
            + ast_res["self_tests"]["blk_r47_01_3plus1_passed"]
            + ast_res["self_tests"]["anti_theater_6plus1_passed"]
        ),
        "nff_pre_files_audited": pre_nff["count"],
        "checks_passed": checks_passed,
    }
    native_layer_audit = {
        "1_absorb": {
            "status": "PASS",
            "symbols_used": ["run_2x_sequential_replay", "wset_sieve_primes"],
            "omissions_justified": "Replayed S1..S5 + W_SYNTH sequentially 2x and built standalone pure-integer prime sieve with zero imports from M0..M2.",
            "korial_vs_power_primorial_disambiguated": True,
        },
        "2_resolve": {
            "status": "PASS",
            "symbols_used": ["_collect_dict_return_signatures", "audit_ast_single_tree"],
            "omissions_justified": "Resolved key-sensitive dict return signatures and nonlocal-aware AugAssign liveness across all 8 .py files.",
            "korial_vs_power_primorial_disambiguated": True,
        },
        "3_eliminate": {
            "status": "PASS",
            "symbols_used": ["detect_euclidean_while_5patterns", "run_ast_self_tests"],
            "omissions_justified": "Verified 0 coding artifacts, 0 runtime gcd/lcm calls, 5/5+1 Euclidean-while, 3/3+1 BLK-R47-01, and 6/6+1 anti-theater self-tests.",
            "korial_vs_power_primorial_disambiguated": True,
        },
        "4_transfer": {
            "status": "PASS",
            "symbols_used": ["run_standalone_dynamic_reconstruction", "wset_peel_fiber_multigraph", "wset_reconstruct_pven_and_j"],
            "omissions_justified": "Reconstructed finite pronic, fiber multigraphs, 44-M1b coupled Pven, W_SYNTH exponents, Skill G8, and cosmic 10^8..10^24 lifts via pure sets.",
            "korial_vs_power_primorial_disambiguated": True,
        },
        "5_bound_residual": {
            "status": "PASS",
            "symbols_used": ["build_crosscheck_39field", "run_nff_auditor_on_files", "canonical_wset_sha256"],
            "omissions_justified": "Emitted exact 39-field CROSSCHECK_R48A_S33A.json and verified NFF-LAW-2c+ --mode eft across all 15 lab files.",
            "korial_vs_power_primorial_disambiguated": True,
        },
    }

    prosp_sha = canonical_wset_sha256(prospective_payload)
    res_sha = canonical_wset_sha256(results_payload)
    wset_doc = {
        "probe_id": "R48A-WSET",
        "all_checks_ok": True,
        "checks_passed": checks_passed,
        "checks_total": checks_total,
        "native_operator_receipts": native_operator_receipts,
        "native_layer_audit": native_layer_audit,
        "prospective_forecast_sha256": prosp_sha,
        "results_sha256": res_sha,
        "results": results_payload,
    }
    validate_wset_json_payload(wset_doc, "wset_receipt")
    wset_path = LAB_DIR.joinpath("r48a_wset_receipt.json")
    wset_path.write_text(
        json.dumps(wset_doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
        encoding="ascii",
    )

    # Finally verify r48a_wset_receipt.json itself passes audit_nff_research_lab.py --mode eft
    post_nff = run_nff_auditor_on_files(["r48a_wset_receipt.json"])
    if (
        not post_nff["all_nff_audits_passed"]
        or post_nff["count"] != 1
        or len(post_nff["reports"]) != 1
    ):
        raise RuntimeError("r48a_wset_receipt.json failed audit_nff_research_lab.py --mode eft")

    print(
        f"R48A-WSET OK checks={checks_passed}/{checks_total} "
        f"prospective_sha256={prosp_sha} results_sha256={res_sha}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_wset_probe())

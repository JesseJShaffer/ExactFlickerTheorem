"""Check the local mission list and construct a private Lean declaration index for this room."""
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
DAG = EFT.parent / "CrystalCaverns/TheoremCrystal/eft_dag.py"
CORPUS = "colton_closure"


def crystal(*args):
    result = subprocess.check_output([sys.executable, "-B", str(DAG), *args], cwd=HERE)
    return json.loads(result)


def index(db):
    # The standard production preset only discovers previously registered labs.
    # Extend its file list and local module names in this process only.
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(DAG.parent))
    import build_crystal as bc
    original_files, original_name = bc.discover_lean_files, bc.infer_import_path

    def files(canon_by_rel, preset="eft", include_all_research=False):
        base = original_files(canon_by_rel, preset, include_all_research)
        base = [entry for entry in base if entry[2].parent != HERE]
        return base + [(CORPUS, path.relative_to(EFT).as_posix(), path, None)
                       for path in sorted(HERE.glob("*.lean"))]

    def local_name(corpus, rel_path, canon_meta):
        if corpus == CORPUS:
            return Path(rel_path).stem
        return original_name(corpus, rel_path, canon_meta)

    bc.discover_lean_files, bc.infer_import_path = files, local_name
    assert db.is_relative_to(HERE) and not db.exists()
    bc.build_database(db_path=db, ro_db_path=None, portable_path=None, preset="eft")


def check(work):
    db = work / "local.sqlite"
    index(db)
    report = crystal("--db", db, "--json", "drift-check", CORPUS)
    result = {"drift": report, "cutsets": {}}
    required = [
        "wheel2310_chebyshev_psi_certified", "three_channel_disjoint_refactorable_lower",
        "colton_conjecture_unconditional","colton_unconditional_tail_from_one_million",
        "abel_closed_lower", "colton_tail_with_square_saving",
        "colton_monotone_block_interval", "colton_prefix_1053070",
    ]
    result["mission"] = "P6-PEGBOARD-V342-COLTON-ALL-NAT-CLOSURE"
    with sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True) as conn:
        hashes = dict(conn.execute("SELECT import_path,sha256 FROM lean_modules WHERE corpus=?", (CORPUS,)))
        result["direct_rc_import_flags"] = [row[0] for row in conn.execute(
            "SELECT import_path FROM lean_modules WHERE corpus=? AND quarantined_rc<>0", (CORPUS,))]
        result["missing_pillars"] = [row[0] for row in conn.execute(
            "SELECT import_path FROM lean_modules WHERE corpus=? AND pillar_tags='[]'", (CORPUS,))]
        decls = dict(conn.execute("""
          SELECT d.name,m.import_path FROM lean_decls d JOIN lean_modules m ON m.id=d.module_id
          WHERE m.corpus=? AND m.forbidden_count=0 AND m.tombstone_flags='[]'""", (CORPUS,)))
        calls = conn.execute("""
          SELECT DISTINCT m.canonical_index,b.name FROM lean_decl_edges e
          JOIN lean_decls a ON a.id=e.src_decl_id JOIN lean_modules src ON src.id=a.module_id
          JOIN lean_decls b ON b.id=e.dst_decl_id JOIN lean_modules m ON m.id=b.module_id
          WHERE src.corpus=? AND m.corpus='canonical' ORDER BY 1,2""", (CORPUS,))
        used = {}
        for k, name in calls:
            used.setdefault(k, []).append(name)
    result["uses_real_syntax"] = sorted(p.stem for p in HERE.glob("*.lean") if "ℝ" in p.read_text())
    result["canonical_calls"] = used
    result["brief_matches"] = {name: decls.get(name) for name in required}
    for mod, digest in sorted(hashes.items()):
        assert sha256((HERE / (mod + ".lean")).read_bytes()).hexdigest() == digest
        cut = crystal("--db", db, "--json", "cutset", mod, "--corpus", CORPUS)
        result["cutsets"][mod] = {"sha256": digest, "unused": cut["unused_direct_imports"]}
    text = json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    print(text)
    assert report["modules"] == len(hashes) == len(list(HERE.glob("*.lean")))
    assert report["rc_quarantined_modules"] == len(result["direct_rc_import_flags"])
    assert not any(report[k] for k in ("forbidden_tokens",
        "tombstone_0xff_hits", "tombstoned_modules", "modules_with_zero_key_pillars"))
    assert all(not c["unused"] for c in result["cutsets"].values())
    assert all(result["brief_matches"].values()) and {68,150,151} <= used.keys()
    # Preserve both time windows. Never silently replace the launch baseline.
    history = {}
    for stamp in ("crystal_masters.sha256","crystal_before_seal.sha256"):
        checks = []
        for entry in (HERE / stamp).read_text().splitlines():
            expected, path = entry.split()
            actual = sha256((EFT / path).read_bytes()).hexdigest()
            checks.append(dict(master=Path(path).name,expected=expected,observed=actual,
                               matched=(expected==actual)))
        assert len(checks) == 6 and len({r["master"] for r in checks}) == 6
        history[stamp] = {"matching":sum(r["matched"] for r in checks), "details":checks}
    result["master_verification"] = history
    result["launch_exceptions"] = [row["master"] for row in history["crystal_masters.sha256"]["details"]
                                   if not row["matched"]]
    result["seal_exceptions"] = [row["master"] for row in history["crystal_before_seal.sha256"]["details"]
                                 if not row["matched"]]
    text = json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    (HERE / "crystal_audit.txt").write_text(text)
    print("Since launch",history["crystal_masters.sha256"]["matching"],"/6",result["launch_exceptions"])
    print("During seal",history["crystal_before_seal.sha256"]["matching"],"/6",result["seal_exceptions"])
    assert not result["seal_exceptions"]


if __name__ == "__main__":
    assert __debug__
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        check(Path(tmp))

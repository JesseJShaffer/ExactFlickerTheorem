"""Check the local mission list and construct a private Lean declaration index for this room."""
from hashlib import sha256
import json
import re
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
DAG = EFT.parent / "CrystalCaverns/TheoremCrystal/eft_dag.py"
CORPUS = "grh_asym4"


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
    node = "P5-GRH-V345B-ASYM4-WEYL-FEJER-CAPSTONE"
    dossiers = {node: crystal("--json", "node", node)["required_decls"]}
    assert len(dossiers[node]) == 4
    required = [d for names in dossiers.values() for d in names]
    result["brief_requirements"] = dossiers
    with sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True) as conn:
        hashes = dict(conn.execute("SELECT import_path,sha256 FROM lean_modules WHERE corpus=?", (CORPUS,)))
        result["analytic_only"] = [row[0] for row in conn.execute(
            "SELECT import_path FROM lean_modules WHERE corpus=? AND quarantined_rc<>0", (CORPUS,))]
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
    result["canonical_calls"] = used
    result["brief_matches"] = {name: decls.get(name) for name in required}
    for mod, digest in sorted(hashes.items()):
        assert sha256((HERE / (mod + ".lean")).read_bytes()).hexdigest() == digest
        cut = crystal("--db", db, "--json", "cutset", mod, "--corpus", CORPUS)
        # The current shelf's import lexer stops at 'all' on 'import all X'.
        # Check every spelling against the declaration-level reachability as well.
        src=(HERE/(mod+".lean")).read_text()
        direct=re.findall(r"(?m)^(?:public )?import (?:all )?([\w.]+)",src)
        used_paths=set(cut["same_corpus_used_modules"])
        used_paths.update(v.split(" ",1)[1] for v in cut["external_used_modules"])
        assert set(direct)<=used_paths,(mod,set(direct)-used_paths)
        result["cutsets"][mod] = {"sha256": digest, "unused": cut["unused_direct_imports"],
                                  "reached_direct":direct}
    text = json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    print(text)
    assert report["modules"] == len(hashes) == 4
    assert report["rc_quarantined_modules"] == len(result["analytic_only"])
    assert not any(report[k] for k in ("forbidden_tokens",
        "tombstone_0xff_hits", "tombstoned_modules", "modules_with_zero_key_pillars"))
    assert all(not c["unused"] for c in result["cutsets"].values())
    assert all(result["brief_matches"].values()) and {120,123,150} <= used.keys()
    (HERE / "crystal_audit.txt").write_text(text)


if __name__ == "__main__":
    assert __debug__
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        check(Path(tmp))

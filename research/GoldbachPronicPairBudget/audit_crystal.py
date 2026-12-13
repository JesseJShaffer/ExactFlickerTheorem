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
CORPUS = "gb_pronic_active"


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
    # Mission names from the user brief. Do not modify the roadmap database.
    dossiers = {"P3-GB-PRONIC-PAIRBUDGET": [
        "pronic", "pronicFloor", "pronic_floor_unique", "pronic_reciprocal_bracket",
        "pronic_relative_overshoot", "pronicHarmonicUpper", "pronic_harmonic_bracket",
        "pronic_sixth_scale", "extremis_pronic_curve_cs", "pairMassRat", "diagRat", "offDiagRat",
        "offDiag_le_zero_iff", "pairBudgetRat", "pairMass_lt_pairBudget_iff",
        "extremis_pair_budget_receiver", "coincidence_step_lock", "shared_late_step",
        "single_shared_late_prime", "P_ext", "extremis_subset_P_ext", "carrier_pairMass_le",
        "residue_average_identity", "nonzero_residue_average", "total_residue_cap",
        "orthogonal_quotient_lift", "pronicPairBudgetRat", "DecoupledPairBudgetPass",
        "goldbach_of_decoupled_pair_budget", "same_rung_obstruction", "budget_first_moment",
        "late_pronic_read", "decoupling_interval_iff", "decoupling_iff_signed"]}
    required = [d for names in dossiers.values() for d in names]
    result["brief_requirements"] = dossiers
    with sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True) as conn:
        hashes = dict(conn.execute("SELECT import_path,sha256 FROM lean_modules WHERE corpus=?", (CORPUS,)))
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
        result["cutsets"][mod] = {"sha256": digest, "unused": cut["unused_direct_imports"]}
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    print(text)
    assert report["modules"] == len(hashes) == 4
    assert not any(report[k] for k in ("forbidden_tokens", "rc_quarantined_modules",
        "tombstone_0xff_hits", "tombstoned_modules", "modules_with_zero_key_pillars"))
    assert all(not c["unused"] for c in result["cutsets"].values())
    assert all(result["brief_matches"].values()) and {26, 86, 151, 163} <= used.keys()
    (HERE / "crystal_audit.txt").write_text(text)


if __name__ == "__main__":
    assert __debug__
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        check(Path(tmp))

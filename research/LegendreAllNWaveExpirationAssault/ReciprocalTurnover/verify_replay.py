"""Run two independent processes against the same pinned local and sealed Python sources."""
import ast
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
def inputs():
    files=list(HERE.glob("*.py")) + [HERE.parent/p for p in
             ("ReciprocalBands/signed_shell.py","replay.py","rank_replay.py")]
    return {str(p.relative_to(HERE.parent)):sha256(p.read_bytes()).hexdigest()
            for p in sorted(files)}

def main():
    assert __debug__
    hashes=inputs()
    for name in hashes:
        tree=ast.parse((HERE.parent/name).read_text())
        assert not any((isinstance(x,ast.Constant) and type(x.value).__name__ in ("complex","float"))
                       or (isinstance(x,ast.Name) and x.id in ("float","complex"))
                       for x in ast.walk(tree))
    def run():
        return subprocess.check_output([sys.executable,"-B","check_turnover.py"],cwd=HERE)
    first=run()
    print("First process checked",len(first),"bytes",flush=True)
    second=run()
    assert first==second and hashes==inputs()
    assert json.loads(first)["all_checks_ok"]
    (HERE/"receipt_turnover.json").write_bytes(first)
    audit={"processes":2,"byte_identical":True,"bytes":len(first),
           "sha256":sha256(first).hexdigest(),"sources":hashes}
    (HERE/"replay_audit.txt").write_text(json.dumps(audit,sort_keys=True,indent=2)+"\n")
    print("Identical replay",audit["sha256"],flush=True)

if __name__=="__main__":
    main()

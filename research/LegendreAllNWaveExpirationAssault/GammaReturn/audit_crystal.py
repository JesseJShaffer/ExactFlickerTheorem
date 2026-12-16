"""Use the sealed local Crystal driver with a private database created under .work."""
from hashlib import sha256
import importlib.util
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
source = HERE.parent / "ReciprocalTurnover/audit_crystal.py"
assert sha256(source.read_bytes()).hexdigest() == "50ab66e166f1d0a5f1541d67dfdb2de2b754c257ff58beacee98270d76804702"
spec = importlib.util.spec_from_file_location("local_crystal",source)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.HERE = HERE
driver.CORPUS = "leg362_gammareturn"

# Add only the sealed upstream family to the scratch index. Use short
# module names exactly as in the replay compiler, in a distinct corpus.
sys.path.insert(0, str(driver.DAG.parent))
import build_crystal as bc
from verify_kernel import driver as kernel
parents=tuple(kernel.sealed_sources().values())
discover=bc.discover_lean_files
infer=bc.infer_import_path

def with_parent(*args):
    base=[v for v in discover(*args) if v[2] not in parents]
    return base+[("leg362_sealed_gammacrossing",p.relative_to(driver.EFT).as_posix(),p,None)
                 for p in parents]

def parent_name(corpus,rel,meta):
    if corpus=="leg362_sealed_gammacrossing":
        return Path(rel).stem
    return infer(corpus,rel,meta)

bc.discover_lean_files=with_parent
bc.infer_import_path=parent_name

if __name__ == "__main__":
    assert __debug__
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        driver.check(Path(tmp))

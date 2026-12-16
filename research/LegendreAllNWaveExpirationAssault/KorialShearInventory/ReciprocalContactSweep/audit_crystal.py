"""Use the sealed local Crystal driver with a private database created under .work."""
from hashlib import sha256
import importlib.util
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
source = HERE.parents[1] / "ReciprocalTurnover/audit_crystal.py"
assert sha256(source.read_bytes()).hexdigest() == "50ab66e166f1d0a5f1541d67dfdb2de2b754c257ff58beacee98270d76804702"
spec = importlib.util.spec_from_file_location("local_crystal",source)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.HERE = HERE
driver.CORPUS = "leg360_reciprocal_contact_sweep"

if __name__ == "__main__":
    assert __debug__
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        driver.check(Path(tmp))

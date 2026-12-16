"""Build with promoted v3.60 imports and the sealed lab source manifests."""
from hashlib import sha256
from pathlib import Path
import importlib.util
import re
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
BANDS = BASE / "ReciprocalBands"
TURN = BASE / "ReciprocalTurnover"
LAG = BASE / "UpperStrikeLag"
PROD = BASE.parents[1] / "Goldbach/Research"
ANALYTIC = {p.stem for p in HERE.glob("Analytic*.lean")}
sys.dont_write_bytecode = True


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def closure(roots):
    pins = {}
    locations = {}
    for root in (BASE, BANDS, TURN, LAG, BASE/"ContactReserve", BASE/"OwnerPressure", BASE/"BilateralRead", BASE/"ReciprocalCubicShear",BASE/"SignedCrossingBudget",BASE/"ComplementPressure",BASE/"LabelOccupancy",BASE/"CombWindowGram",BASE/"StrikeEnergySupply",BASE/"SharedPairPressure",BASE/"SharedPairPressure/Controls",BASE/"KorialShearInventory",BASE/"KorialShearInventory/LongLag",BASE/"KorialShearInventory/CarryStrip",BASE/"KorialShearInventory/TensorRectangles",BASE/"KorialShearInventory/LowerPairShear", BASE/"KorialShearInventory/WaveGrid",BASE/"KorialShearInventory/SharedWavePrice",BASE/"KorialShearInventory/DualWaveSupply",BASE/"KorialShearInventory/SourceTensor"):
        pins[root] = {name: code for code, name in
                      (line.split("  ", 1) for line in (root / "SHA256SUMS").read_text().splitlines())}
        for path in root.glob("*.lean"):
            assert path.stem not in locations
            locations[path.stem] = path
    names = {}
    for lab in ("LegendreWaveSurvival", "LegendreReciprocalBands", "LegendreReciprocalTurnover", "LegendreBilateralRead"):
        for p in (PROD/lab).glob("*.lean"):
            if p.stem in locations:
                names[p.stem] = "Goldbach.Research." + lab + "." + p.stem
    dest = HERE / ".work/linked"
    dest.mkdir(parents=True, exist_ok=True)
    def checked(path):
        actual = digest(path)
        assert pins[path.parent][path.name] == actual, path
        return actual
    def expand(match):
        return "import " + names.get(match[1], match[1])
    def imports(s):
        return re.findall(r"(?m)^import ([\w.]+)",s)
    stack = list(roots)
    linked, log = {}, []
    while stack:
        m = stack.pop()
        if m in linked or m not in locations:
            continue
        p = locations[m]
        source = p.read_text()
        text = re.sub(r"(?m)^import ([\w.]+)", expand, source)
        path = dest / p.name
        path.write_text(text)
        log.append(f"{checked(p)}  {p.relative_to(BASE)}  build {digest(path)}")
        linked[m] = path
        for i in imports(source):
            if i in names:
                official = PROD / names[i].split(".")[-2] / (i+".lean")
                prior = locations[i]
                assert official.read_text() == re.sub(r"(?m)^import ([\w.]+)",expand,prior.read_text())
                log.append(f"{checked(prior)}  {prior.relative_to(BASE)}  promoted {names[i]}")
            else:
                stack.append(i)
    return dict(sorted(linked.items())), sorted(set(log))


def checker(roots=()):
    source = BANDS/"verify_kernel.py"
    assert digest(source) == "30b3e2fbbeb7978b27924b6610feafdf912e8516d95e9e2c1db29e1afaa11a8c"
    spec = importlib.util.spec_from_file_location("sealed_checker",source)
    c = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    c.HERE = HERE
    c.SCRATCH = HERE/".work"
    c.SCRATCH.mkdir(exist_ok=True)
    c.ENV.update(TMPDIR=str(c.SCRATCH),LEAN_NUM_THREADS="2")
    c.NAMES = tuple(sorted(f.stem for f in HERE.glob("*.lean")))
    c.ANALYTIC = ANALYTIC
    needed = list(roots)
    for m in c.NAMES:
        text = (HERE/(m+".lean")).read_text()
        assert len(text.splitlines()) < 220 and not c.BAN.search(text)
        links = re.findall(r"(?m)^import ([\w.]+)",text)
        if m not in ANALYTIC:
            assert "ℝ" not in text and "ℂ" not in text
            assert all(not x.startswith("Analytic") for x in links)
        needed.extend(links)
    prior, entries = closure(needed)
    c.sealed_sources = lambda: prior
    return c, entries


if __name__ == "__main__":
    assert __debug__
    v, entries = checker()
    v.custody(False)
    log = v.verify()
    v.custody(True)
    log[0] = "Reciprocal contact sweep, v3.60 continuation"
    log[2] = f"{len(v.sealed_sources())} sealed lab dependencies validated against upstream manifests"
    (HERE/"upstream.txt").write_text("\n".join(entries)+"\n")
    (HERE/"kernel_audit.txt").write_text("\n".join(log)+"\n")

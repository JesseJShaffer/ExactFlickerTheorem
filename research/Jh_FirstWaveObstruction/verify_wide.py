"""Independent Lean evaluation of the wide proof's executable terms."""
from hashlib import sha256
from pathlib import Path
import json
import shutil
import sys

from probe_wide import lean_projection


BASE = r"""import JhHeadSteps
open ExactFlickerTheorem.Research.FirstWave
def wideCheck (W t h q z : ℕ) : List ℕ :=
  let S := nonsquares (board W t h)
  let U := (t+h)*W-1
  [W,t,h, (if SquareGap W t h then 1 else 0), S.card, earlyExtra S q U z,
    wideBill S W q U z (fun _ => 0),
    wideBill S W q U z (fun p => (wheelBank W t h p).card),
    wideBill S W q U z (fun p => (pairBank W t h p).card),
    wideBill S W q U z (fun p => (stepBank W t h p z).card)]

def stepCheck (W t h q z y : ℕ) : List ℕ :=
  let S := nonsquares (board W t h)
  let U := (t+h)*W-1
  let d := wideBill S W q U z (fun p => (stepBank W t h p y).card)
  [t,y,S.card + earlyExtra S q U z - d,d - wideBill S W q U z (fun _ => 0)]
"""


def digest(data):
    return sha256(data).hexdigest()


def verify_wide(command, work, env):
    here = Path(__file__).resolve().parent
    script = here / "probe_wide.py"
    runs = [work / f"wide{i}.json" for i in (1,2)]
    for f in runs:
        command([sys.executable, "-B", str(script), str(f)], work, env)
        print("Completed", f.name, flush=True)
    payload = runs[0].read_bytes()
    assert payload == runs[1].read_bytes()
    out = [f"Two byte-identical wide replays  {digest(payload)}"]
    for path in (script, here / "wide_clocks.py", here / "cofactor_steps.py", Path(__file__)):
        out.append(f"{path.name}  {digest(path.read_bytes())}")
    for r in json.loads(payload)["results"]:
        w, q, z = r["W"], r["next_prime"], r["head"]
        if w in (6,30):
            n = r["starts_per_height"]
            rows = (f"([1,2].flatMap fun h => (List.range' 1 {n}).map "
                    f"(fun t => wideCheck {w} t h {q} {z}))")
        else:
            pts = [(v["bounds"]["t"],v["bounds"]["h"]) for v in r["samples"]]
            rows = "[" + ",".join(f"wideCheck {w} {t} {h} {q} {z}" for t,h in pts) + "]"
        calls, checks = [], []
        for h, stages in sorted(r["steps"].items()):
            for step in stages:
                if a := step["new_example"]:
                    t,y = a["t"], step["through"]
                    calls.append(f"stepCheck {w} {t} {h} {q} {z} {y}")
                    checks.append([t,y,a["certified_floor"],a["cap"]])
        expr = BASE + f"#eval IO.println (toString {rows})\n"
        expr += "#eval IO.println (toString [" + ",".join(calls) + "])\n"
        result = command(["lean","-DwarningAsError=true","--stdin"],work,env,expr)
        got, stepped = map(json.loads,result.splitlines())
        assert stepped == checks
        if w in (6,30):
            assert len(got) == 2*n
            assert digest(json.dumps(got).encode()) == r["lean_fields_sha256"]
        else:
            assert got == [lean_projection(w,v["bounds"]) for v in r["samples"]]
        out.append(f"Lean wide W={w} matched {len(got)} blocks and {len(stepped)} step examples"
                   f"  {digest(result.encode())}")
        print(out[-1], flush=True)
    shutil.copyfile(runs[0],here/"receipt_wide.json")
    return out

"""Generate the independent 128-bit column rectangles for fixed and growing support."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
from weil22_build import HERE, build, mp_spectrum

SHAPES = ("Fejer","Hann","B3","Sonine")
SUPPORTS = ((27720,256), (27720,384), (27720,512), (360360,384), (12252240,512))
FRAMES = [(h,m,s) for h,m in SUPPORTS for s in SHAPES]

def run(replay=False):
    build()
    rule = mp_spectrum.gauss().encode()
    base = HERE / "weil_columns"
    base.mkdir(exist_ok=True)
    def frame(args):
        h,m,s = args
        name = f"{h}_{m}_{s}.tab"
        data = subprocess.check_output([HERE/"weil22_mp", str(h), str(m), s, "128"], input=rule)
        if replay:
            if (base/name).read_bytes() != data:
                raise ValueError(f"Independent column byte replay failed for {name}")
        else:
            (base/name).write_bytes(data)
        print(name,flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(frame, FRAMES[::-1]))

if __name__ == "__main__":
    run("--replay" in sys.argv)

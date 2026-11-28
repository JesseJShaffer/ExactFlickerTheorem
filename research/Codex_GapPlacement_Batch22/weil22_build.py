"""Build the read-only Batch 21 directed MPFR column producer into this workbench."""
import os
import subprocess
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "Codex_GapPlacement_Batch21"
os.environ.update(TMPDIR=str(HERE), OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
# Bind the project NumPy/SciPy ABI before historical helpers extend sys.path.
import numpy
import scipy.linalg
sys.path.insert(0, str(OLD))
import mp_spectrum
import gmpy2
os.environ.update(TMPDIR=str(HERE), OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")

def build():
    subprocess.run(["g++", "-O3", "-std=c++17", "-I"+str(Path(gmpy2.__file__).parent),
                    str(OLD / "weil_mp.cpp"), "-o", str(HERE / "weil22_mp"), "-l:libmpfr.so.6","-lgmp"],
                   env=dict(os.environ, TMPDIR=str(HERE)), check=True)

if __name__ == "__main__":
    build()

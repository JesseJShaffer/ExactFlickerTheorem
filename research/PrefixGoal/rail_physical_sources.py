"""Physical source projections for the 420-wave Jensen rail."""
import ctypes
from functools import cache
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WAVE = 420
LIMIT = 1 << 30


@cache
def _compiled_projection():
    import numpy as np

    # Stay inside the isolated workbench, including the compiler's temporary files.
    scratch = TemporaryDirectory(prefix=".rail-build-", dir=HERE)
    library = Path(scratch.name) / "rail_pulse.so"
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-shared", "-fPIC",
                    str(HERE / "rail_square_pulse.cpp"), "-o", str(library)],
                   env={**os.environ, "TMPDIR": scratch.name}, check=True)
    project = ctypes.CDLL(str(library)).rail_prime_addresses
    project.argtypes = (ctypes.c_uint32, ctypes.c_uint32,
                        np.ctypeslib.ndpointer(dtype=np.uint32, ndim=1, flags="C_CONTIGUOUS"))
    project.restype = ctypes.c_size_t
    return project, scratch


def prime_addresses(first, stop):
    """Evaluate the square-onset factors at each physical copy in [first,stop)."""
    import numpy as np

    if not 2 <= first <= stop <= LIMIT + 1:
        raise ValueError("outside the supported physical prefix")
    project, _scratch = _compiled_projection()
    addresses = np.empty(stop - first, dtype=np.uint32)
    count = project(first, stop, addresses)
    return addresses[:count]


def prime_prefix(limit):
    for first in range(2, limit + 1, 1 << 18):
        for n in prime_addresses(first, min(first + (1 << 18), limit + 1)):
            yield int(n)


def division_profile(n):
    """Literal quotient/depth read, independent of the compiled prime projection."""
    if n < 1:
        raise ValueError("a source address must be positive")
    cofactor = n
    p = 2
    while p * p <= cofactor:
        depth = 0
        while cofactor % p == 0:
            cofactor //= p
            depth += 1
        if depth:
            yield p, depth
        # Smaller sources have been exhausted, so a composite candidate cannot hit.
        p = 3 if p == 2 else p + 2
    if cofactor > 1:
        yield cofactor, 1


def mobius_at(n):
    sign = 1
    for _, depth in division_profile(n):
        if depth > 1:
            return 0
        sign = -sign
    return sign


def lifted_powers(limit, sources):
    for p in sources:
        if p > isqrt(limit):
            break
        n, depth = p * p, 2
        while n <= limit:
            yield n, p, depth
            n *= p
            depth += 1

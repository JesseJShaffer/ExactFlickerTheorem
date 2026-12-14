"""Auto-compiler and ctypes loader for the documented C++17 exact-integer layer.

All compiled artifacts live strictly outside `.git` under `$EFT_SPACE_DIR/bin/`.
"""
from __future__ import annotations

import ctypes
import sqlite3
import subprocess
from pathlib import Path
from typing import Any, Dict, Optional

from ..ref.space_access import EFTSpace, resolve_space_dir

NATIVE_SRC_DIR = Path(__file__).resolve().parent
ALLGAPS_SQL_DEFAULT = (
    Path(__file__).resolve().parents[2]
    / "prime_gaps_merit20"
    / "gap_evolution_00_to_11_suite"
    / "allgaps.sql"
)


class WindowSummaryStruct(ctypes.Structure):
    _pack_ = 1
    _fields_ = [
        ("total_count", ctypes.c_uint64),
        ("prime_count", ctypes.c_uint64),
        ("square_count", ctypes.c_uint64),
        ("coprime30_count", ctypes.c_uint64),
        ("coprime210_count", ctypes.c_uint64),
        ("species14_counts", ctypes.c_uint64 * 14),
        ("native8_counts", ctypes.c_uint64 * 9),
        ("pseudo9_counts", ctypes.c_uint64 * 9),
        ("newton3_counts", ctypes.c_uint64 * 4),
        ("rotor_quad_counts", ctypes.c_uint64 * 4),
        ("chi4_sum", ctypes.c_int64),
        ("liouville_sum", ctypes.c_int64),
    ]


class GoldbachOMCReportStruct(ctypes.Structure):
    _pack_ = 1
    _fields_ = [
        ("M", ctypes.c_uint64),
        ("R_M_card", ctypes.c_uint64),
        ("G_M_card", ctypes.c_uint64),
        ("PC_card", ctypes.c_uint64),
        ("CP_card", ctypes.c_uint64),
        ("CC_card", ctypes.c_uint64),
        ("K_strict", ctypes.c_uint64),
        ("G_strict", ctypes.c_uint64),
        ("D_diag", ctypes.c_uint64),
        ("U_strict", ctypes.c_uint64),
        ("paired_matrix_9x9", ctypes.c_uint64 * 81),
        ("active_depth_hist", ctypes.c_uint64 * 12),
    ]


def compile_native_binaries(space_dir: Optional[Path] = None, force: bool = False) -> Dict[str, Path]:
    """Compile `eft_space_builder.cpp` and `eft_fast_kernels.cpp` into `$EFT_SPACE_DIR/bin/`."""
    root = resolve_space_dir(space_dir)
    bin_dir = root / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)

    builder_src = NATIVE_SRC_DIR / "eft_space_builder.cpp"
    builder_bin = bin_dir / "build_eft_spaces"
    if force or not builder_bin.is_file() or builder_bin.stat().st_mtime < builder_src.stat().st_mtime:
        subprocess.run(
            [
                "g++",
                "-O3",
                "-std=c++17",
                "-pthread",
                "-Wall",
                "-Wextra",
                str(builder_src),
                "-o",
                str(builder_bin),
            ],
            check=True,
        )

    kernel_src = NATIVE_SRC_DIR / "eft_fast_kernels.cpp"
    kernel_so = bin_dir / "libeft_native.so"
    if force or not kernel_so.is_file() or kernel_so.stat().st_mtime < kernel_src.stat().st_mtime:
        subprocess.run(
            [
                "g++",
                "-O3",
                "-std=c++17",
                "-shared",
                "-fPIC",
                "-Wall",
                "-Wextra",
                str(kernel_src),
                "-o",
                str(kernel_so),
            ],
            check=True,
        )

    return {"builder_bin": builder_bin, "kernel_so": kernel_so}


def ensure_allgaps_sqlite(space_dir: Optional[Path] = None, sql_path: Optional[Path] = None) -> Path:
    """Import `allgaps.sql` into `$EFT_SPACE_DIR/space2_lemniscate_complex/allgaps_cache.sqlite`."""
    root = resolve_space_dir(space_dir)
    s2_dir = root / "space2_lemniscate_complex"
    s2_dir.mkdir(parents=True, exist_ok=True)
    db_path = s2_dir / "allgaps_cache.sqlite"
    src_sql = Path(sql_path) if sql_path is not None else ALLGAPS_SQL_DEFAULT
    if db_path.is_file() and db_path.stat().st_size > 1024:
        return db_path
    if not src_sql.is_file():
        raise FileNotFoundError(f"allgaps.sql not found at {src_sql}")
    tmp_db = s2_dir / "allgaps_cache.sqlite.tmp"
    if tmp_db.exists():
        tmp_db.unlink()
    conn = sqlite3.connect(str(tmp_db))
    try:
        script = src_sql.read_text(encoding="utf-8", errors="replace")
        conn.executescript(script)
        conn.commit()
    finally:
        conn.close()
    tmp_db.replace(db_path)
    return db_path


def ensure_spaces_built(
    limit_N: int = 10_000_000,
    space_dir: Optional[Path] = None,
    threads: int = 6,
    force: bool = False,
) -> Dict[str, Any]:
    """Ensure Spaces #1 & #2 (`N = 10,000,000+`) and `allgaps_cache.sqlite` are built and verified."""
    root = resolve_space_dir(space_dir)
    bins = compile_native_binaries(root, force=force)
    m1 = root / "space1_coordinate_grid" / "manifest_space1.json"
    m2 = root / "space2_lemniscate_complex" / "manifest_space2.json"
    need_build = force or (not m1.is_file()) or (not m2.is_file())
    if not need_build:
        import json

        d1 = json.loads(m1.read_text(encoding="utf-8"))
        if int(d1.get("limit_N", 0)) < limit_N:
            need_build = True
    if need_build:
        subprocess.run(
            [str(bins["builder_bin"]), str(root), str(limit_N), str(threads)],
            check=True,
        )
    db_path = ensure_allgaps_sqlite(root)
    return {"space_dir": str(root), "builder_bin": str(bins["builder_bin"]), "kernel_so": str(bins["kernel_so"]), "allgaps_db": str(db_path)}


class NativeEFTKernels:
    """Typed ctypes wrapper around `libeft_native.so` bound to an open `EFTSpace`."""

    def __init__(self, space: EFTSpace) -> None:
        self.space = space
        bins = compile_native_binaries(space.root)
        self._lib = ctypes.CDLL(str(bins["kernel_so"]))

        self._lib.eft_window_summary_sweep.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.POINTER(WindowSummaryStruct),
        ]
        self._lib.eft_window_summary_sweep.restype = ctypes.c_int

        self._lib.eft_goldbach_omc_census.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.POINTER(GoldbachOMCReportStruct),
        ]
        self._lib.eft_goldbach_omc_census.restype = ctypes.c_int

        self._lib.eft_wave_flicker_transition.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        self._lib.eft_wave_flicker_transition.restype = ctypes.c_int

        self._lib.eft_prime_gap_energy_scan.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        self._lib.eft_prime_gap_energy_scan.restype = ctypes.c_int

        # Read-only mmap: extract base address cleanly via CPython buffer protocol
        self._card_ptr = self._mmap_addr(space._mm_card)
        self._comp_ptr = self._mmap_addr(space._mm_comp)
        self._pbank_ptr = self._mmap_addr(space._mm_pbank)

    @staticmethod
    def _mmap_addr(mm: Any) -> int:
        # Obtain read-only buffer address cleanly in CPython stdlib without mutating mmap
        buf_ptr = ctypes.c_void_p()
        buf_len = ctypes.c_ssize_t()
        # Use PyObject_GetBuffer via ctypes.pythonapi
        class Py_buffer(ctypes.Structure):
            _fields_ = [
                ("buf", ctypes.c_void_p),
                ("obj", ctypes.py_object),
                ("len", ctypes.c_ssize_t),
                ("itemsize", ctypes.c_ssize_t),
                ("readonly", ctypes.c_int),
                ("ndim", ctypes.c_int),
                ("format", ctypes.c_char_p),
                ("shape", ctypes.POINTER(ctypes.c_ssize_t)),
                ("strides", ctypes.POINTER(ctypes.c_ssize_t)),
                ("suboffsets", ctypes.POINTER(ctypes.c_ssize_t)),
                ("internal", ctypes.c_void_p),
            ]
        view = Py_buffer()
        rc = ctypes.pythonapi.PyObject_GetBuffer(ctypes.py_object(mm), ctypes.byref(view), 0)
        if rc != 0:
            raise RuntimeError("PyObject_GetBuffer failed on mmap")
        addr = int(view.buf)
        ctypes.pythonapi.PyBuffer_Release(ctypes.byref(view))
        _ = (buf_ptr, buf_len)
        return addr

    def window_summary(self, lo: int, hi: int) -> Dict[str, Any]:
        out = WindowSummaryStruct()
        rc = self._lib.eft_window_summary_sweep(
            self._card_ptr, self._comp_ptr, self.space.limit_N, lo, hi, ctypes.byref(out)
        )
        if rc != 0:
            raise ValueError(f"eft_window_summary_sweep failed for [{lo}, {hi}]")
        return {
            "lo": lo,
            "hi": hi,
            "total_count": int(out.total_count),
            "prime_count": int(out.prime_count),
            "square_count": int(out.square_count),
            "coprime30_count": int(out.coprime30_count),
            "coprime210_count": int(out.coprime210_count),
            "species14_counts": [int(x) for x in out.species14_counts],
            "native8_counts": [int(x) for x in out.native8_counts],
            "pseudo9_counts": [int(x) for x in out.pseudo9_counts],
            "newton3_counts": [int(x) for x in out.newton3_counts],
            "rotor_quad_counts": [int(x) for x in out.rotor_quad_counts],
            "chi4_sum": int(out.chi4_sum),
            "liouville_sum": int(out.liouville_sum),
        }

    def goldbach_omc_census(self, M: int) -> Dict[str, Any]:
        out = GoldbachOMCReportStruct()
        rc = self._lib.eft_goldbach_omc_census(self._card_ptr, self.space.limit_N, M, ctypes.byref(out))
        if rc != 0:
            raise ValueError(f"eft_goldbach_omc_census failed for M={M}")
        return {
            "E": 2 * M,
            "M": int(out.M),
            "R_M_card": int(out.R_M_card),
            "G_M_card": int(out.G_M_card),
            "PC_card": int(out.PC_card),
            "CP_card": int(out.CP_card),
            "CC_card": int(out.CC_card),
            "K_strict": int(out.K_strict),
            "G_strict": int(out.G_strict),
            "D_diag": int(out.D_diag),
            "U_strict": int(out.U_strict),
            "paired_matrix_9x9": [
                [int(out.paired_matrix_9x9[r * 9 + c]) for c in range(9)] for r in range(9)
            ],
            "active_depth_hist": [int(x) for x in out.active_depth_hist],
        }

    def wave_flicker_transition(
        self, anchor_A: int, coprime_W_bits: int, j1: int, j2: int
    ) -> Dict[str, int]:
        arr = (ctypes.c_uint64 * 8)()
        rc = self._lib.eft_wave_flicker_transition(
            self._card_ptr, self.space.limit_N, anchor_A, coprime_W_bits, j1, j2, arr
        )
        if rc != 0:
            raise ValueError(f"eft_wave_flicker_transition failed for A={anchor_A}, j1={j1}, j2={j2}")
        return {
            "K": int(arr[0]),
            "P_j1": int(arr[1]),
            "P_j2": int(arr[2]),
            "departing_primes": int(arr[3]),
            "arriving_primes": int(arr[4]),
            "owner_turnover": int(arr[5]),
            "same_owner_composites": int(arr[6]),
            "frontier_j2_composites": int(arr[7]),
            "net_drift_D": int(arr[1]) - int(arr[2]),
        }

    def prime_gap_energy_scan(self, start_idx: int, end_idx: int) -> Dict[str, int]:
        arr = (ctypes.c_uint64 * 6)()
        rc = self._lib.eft_prime_gap_energy_scan(
            self._pbank_ptr, self.space.prime_count, start_idx, end_idx, arr
        )
        if rc != 0:
            raise ValueError(f"eft_prime_gap_energy_scan failed for [{start_idx}, {end_idx}]")
        return {
            "gap_count": int(arr[0]),
            "max_gap": int(arr[1]),
            "max_gap_start_p": int(arr[2]),
            "sum_gaps": int(arr[3]),
            "sum_gap_sq": int(arr[4]),
            "twin_count": int(arr[5]),
        }

"""Zero-copy `mmap` reader over Precomputed Spaces #1 & #2 plus Layer-3 on-demand
PrimeEX-6, Step-173 cube tower, Complementary-Defect OMC, GridCoord `#010`/`#013`,
and `#163` lifted quotient shear `(Q_{pd}, R_{pd})`.

Strictly pure Python-3 stdlib (`mmap`, `struct`, `os`, `json`, `pathlib`, `sqlite3`).
"""
from __future__ import annotations

import json
import mmap
import os
import sqlite3
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Tuple

from .spec_contracts import exact_common_divisor, lean_spec

DEFAULT_SPACE_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space")

CARDINAL_FMT = "<16I16B"
CARDINAL_SIZE = struct.calcsize(CARDINAL_FMT)  # 80 bytes
assert CARDINAL_SIZE == 80

COMPLEX_FMT = "<4Q4I2i8B"
COMPLEX_SIZE = struct.calcsize(COMPLEX_FMT)  # 64 bytes
assert COMPLEX_SIZE == 64

ZERO_PAIR_FMT = "<2I"
ZERO_PAIR_SIZE = struct.calcsize(ZERO_PAIR_FMT)  # 8 bytes
ZERO_CHUNK_SPAN = 1_000_000


def resolve_space_dir(space_dir: Optional[Path] = None) -> Path:
    if space_dir is not None:
        return Path(space_dir)
    env_val = os.environ.get("EFT_SPACE_DIR")
    if env_val:
        return Path(env_val)
    return DEFAULT_SPACE_DIR


@dataclass(frozen=True)
class CardinalRecord:
    """Space #1 exact-integer coordinate record at `X_Cardinal`."""

    x: int
    y_owner: int
    z_owner_cof: int
    gpf: int
    z_gpf_cof: int
    y_square: int
    z_square: int
    sqrt_peeled_div: int
    sqrt_quot_shear: int
    rsc_R: int
    rsc_S: int
    rsc_C: int
    abs_D: int
    abs_T: int
    tau_count: int
    whole_base_H: int
    small_omega: int
    big_omega: int
    active_sqrt_owners: int
    species14_id: int
    native8_id: int
    pseudo9_id: int
    newton_ch3: int
    chi4_code: int
    mod30: int
    mod210: int
    flags: int
    coprime_mask_19up: int
    flog_val: int
    plog_val: int
    dyadic_bitlen: int
    padic_23: int

    @property
    def is_prime(self) -> bool:
        return (self.flags & 1) != 0

    @property
    def is_square(self) -> bool:
        return (self.flags & (1 << 1)) != 0

    @property
    def chi4(self) -> int:
        return 0 if self.chi4_code == 0 else (1 if self.chi4_code == 1 else -1)

    @property
    def is_coprime_30(self) -> bool:
        return (self.flags & (1 << 5)) != 0

    @property
    def is_coprime_210(self) -> bool:
        return (self.flags & (1 << 6)) != 0

    @property
    def v2(self) -> int:
        return self.padic_23 & 0x0F

    @property
    def v3(self) -> int:
        return (self.padic_23 >> 4) & 0x0F


@dataclass(frozen=True)
class ComplexRecord:
    """Space #2 Lemniscate `inv3D` + `!0` + `#146` `NativeOmegaV4` + `#085` Crescent record at `X_Cardinal`."""

    lemn_sq_norm_sq: int
    lemn_owner_norm_sq: int
    crescent_do_num: int
    crescent_denom: int
    gauss_a: int
    gauss_b: int
    eisen_a: int
    eisen_b: int
    signed_bang0_x: int
    neg_qr30_q: int
    quarter_phase: int
    rotor_re_code: int
    rotor_im_code: int
    liouville_code: int
    quadrant_4: int
    octant_8: int
    neg_defect30: int
    complex_flags: int

    @property
    def rotor(self) -> Tuple[int, int]:
        return (self.rotor_re_code - 1, self.rotor_im_code - 1)

    @property
    def liouville(self) -> int:
        return self.liouville_code - 1


# ---------------------------------------------------------------------------
# Layer-3 On-Demand Exact Modular / PrimeEX / Wave-Shear Operators
# ---------------------------------------------------------------------------


@lean_spec("#084", "Operations.ReciprocityRules.ModularComplementRules.omcDefect", "Nat -> Nat -> Nat")
def omc_defect(n: int, m: int) -> int:
    """Complementary-defect coordinate `D_m(n) = (m - n % m) % m = (-n) mod m`."""
    if m <= 0:
        raise ValueError("modulus must be positive")
    return (m - (n % m)) % m


@lean_spec("#084", "Operations.ReciprocityRules.ModularComplementRules.omcDefectDecode", "Nat -> (Nat, Nat) -> Nat")
def omc_defect_decode(m: int, q_val: int, defect: int) -> int:
    """Lossless inverse `(Q, D) -> N = m*(Q + eps) - D`."""
    return m * q_val if defect == 0 else m * (q_val + 1) - defect


@lean_spec("#004+#067", "Operations.OMC.OMC5iBER_Definition.mkOMCComplementFiberEntry", "Nat -> Nat -> Dict")
def prime_ex_encode6(n: int, d: int) -> Dict[str, int]:
    """Full 6-field `PrimeEX(n, d) = (Q, r, eQ, er, eDepth, eMax)` (`n = d^2*eQ + d*er + r`)."""
    if d < 2:
        raise ValueError("PrimeEX base d must be >= 2")
    q_val, r_val = divmod(n, d)
    eQ, er = divmod(q_val, d)
    if n == 0:
        e_depth = 0
        e_max = 0
    else:
        e_depth = 0
        cur = n
        while cur % d == 0:
            cur //= d
            e_depth += 1
        e_max = 0
        pw = d
        while pw <= n:
            e_max += 1
            pw *= d
    return {
        "n": n,
        "d": d,
        "Q": q_val,
        "r": r_val,
        "eQ": eQ,
        "er": er,
        "eDepth": e_depth,
        "eMax": e_max,
        "defect": omc_defect(n, d),
    }


@lean_spec("#004", "Step173.PEXCubeTower", "Nat -> Nat -> Tuple")
def prime_ex_cube_tower(n: int, q: int) -> Tuple[int, int, int, int]:
    """Step-173 3-stage QR tower `(Q_3, r_3, r_2, r_1)` with `n = q^3 Q_3 + q^2 r_3 + q r_2 + r_1`."""
    if q < 2:
        raise ValueError("q must be >= 2")
    q1, r1 = divmod(n, q)
    q2, r2 = divmod(q1, q)
    q3, r3 = divmod(q2, q)
    return (q3, r3, r2, r1)


@lean_spec("#084", "Operations.ReciprocityRules.ModularComplementRules.primeEXCarryPair", "Nat -> Nat -> Nat -> (Nat, Nat)")
def prime_ex_carry_pair(d: int, a: int, b: int) -> Tuple[int, int]:
    """Second-level PrimeEX complementary carry pair `(kappa_0, kappa_1)`."""
    k0 = (a % d + b % d) // d
    k1 = ((a // d) % d + (b // d) % d + k0) // d
    return (k0, k1)


@lean_spec("#084", "Topologies.ModularTopologies.qrSubBorrow", "Nat -> Nat -> Nat -> (Nat, Nat)")
def qr_complement_borrow(d: int, target_E: int, lo_L: int) -> Tuple[int, int]:
    """Exact OMC complement-borrow rule for `U = E - L` modulo `d`."""
    qE, s = divmod(target_E, d)
    qA, r = divmod(lo_L, d)
    if r <= s:
        return (qE - qA, s - r)
    return (qE - qA - 1, s + d - r)


@lean_spec("#010+#013", "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness", "Nat -> Nat -> Nat -> Dict")
def wave_shear_quotient_witness(anchor_A: int, divisor_d: int, x: int) -> Dict[str, int]:
    """Full `#010`/`#013` `(t_wave, r_slot, u_cof, rem)` witness: `A*t_wave + r_slot = d*u_cof + rem = x`."""
    t_wave, r_slot = divmod(x, anchor_A)
    u_cof, rem = divmod(x, divisor_d)
    return {
        "A": anchor_A,
        "d": divisor_d,
        "x": x,
        "t_wave": t_wave,
        "r_slot": r_slot,
        "u_cof": u_cof,
        "rem": rem,
    }


@lean_spec("#163", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence.lifted_quotient_remainder_identity", "Nat -> Nat -> Nat -> (Nat, Nat)")
def lifted_quotient_shear(x: int, d: int, p: int) -> Tuple[int, int]:
    """Exact `#163` lifted quotient shear `(Q_{pd}, R_{pd})` where `Q_{pd} = Q_d // p`, `R_{pd} = R_d + d*(Q_d % p)`."""
    q_d, r_d = divmod(x, d)
    return (q_d // p, r_d + d * (q_d % p))


@lean_spec("#084", "Operations.ReciprocityRules.ModularComplementRules.reciprocalQuotientRail", "Nat -> Nat -> Tuple")
def reciprocal_quotient_rail(n: int, d: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """For `d^2 <= n`: returns `(C_d(n), C_Q(n)) = ((Q, r), (d, r))` sharing exact remainder `r`."""
    q_val, r_val = divmod(n, d)
    return ((q_val, r_val), (d, r_val))


# ---------------------------------------------------------------------------
# Zero-Copy MMAP Accessor for Precomputed Spaces #1 & #2
# ---------------------------------------------------------------------------


class EFTSpace:
    """Zero-copy `mmap` reader over Precomputed Space #1 (`5UP-19UP` Grid) & Space #2 (Lemniscate/Complex)."""

    def __init__(self, space_dir: Optional[Path] = None) -> None:
        self.root = resolve_space_dir(space_dir)
        self.s1_dir = self.root / "space1_coordinate_grid"
        self.s2_dir = self.root / "space2_lemniscate_complex"

        m1_path = self.s1_dir / "manifest_space1.json"
        m2_path = self.s2_dir / "manifest_space2.json"
        if not m1_path.is_file() or not m2_path.is_file():
            raise FileNotFoundError(
                f"Precomputed Spaces #1/#2 not found under {self.root}. "
                f"Build them via `eft_kernel_lib.native.loader.ensure_spaces_built()`."
            )
        self.manifest1: Dict[str, Any] = json.loads(m1_path.read_text(encoding="utf-8"))
        self.manifest2: Dict[str, Any] = json.loads(m2_path.read_text(encoding="utf-8"))
        self.limit_N: int = int(self.manifest1["limit_N"])
        self.prime_count: int = int(self.manifest1["prime_count"])

        self._f_card = open(self.s1_dir / "cardinal_spine.bin", "rb")
        self._mm_card = mmap.mmap(self._f_card.fileno(), 0, access=mmap.ACCESS_READ)

        self._f_pbank = open(self.s1_dir / "prime_bank.bin", "rb")
        self._mm_pbank = mmap.mmap(self._f_pbank.fileno(), 0, access=mmap.ACCESS_READ)

        self._f_pi = open(self.s1_dir / "pi_prefix.bin", "rb")
        self._mm_pi = mmap.mmap(self._f_pi.fileno(), 0, access=mmap.ACCESS_READ)

        self._f_zoff = open(self.s1_dir / "zero_events" / "zero_offsets.bin", "rb")
        self._mm_zoff = mmap.mmap(self._f_zoff.fileno(), 0, access=mmap.ACCESS_READ)
        self._zchunk_files: Dict[int, Any] = {}
        self._zchunk_mmaps: Dict[int, mmap.mmap] = {}

        self._f_comp = open(self.s2_dir / "lemniscate_complex_spine.bin", "rb")
        self._mm_comp = mmap.mmap(self._f_comp.fileno(), 0, access=mmap.ACCESS_READ)

        self._op_counts: Dict[str, int] = {
            "space1_cardinal_reads": 0,
            "space1_prime_bank_reads": 0,
            "space1_zero_event_reads": 0,
            "space2_complex_reads": 0,
        }

    def close(self) -> None:
        for mm in list(self._zchunk_mmaps.values()):
            mm.close()
        for fh in list(self._zchunk_files.values()):
            fh.close()
        self._zchunk_mmaps.clear()
        self._zchunk_files.clear()
        for mm in (self._mm_card, self._mm_pbank, self._mm_pi, self._mm_zoff, self._mm_comp):
            mm.close()
        for fh in (self._f_card, self._f_pbank, self._f_pi, self._f_zoff, self._f_comp):
            fh.close()

    def __enter__(self) -> "EFTSpace":
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    @property
    def op_counts(self) -> Dict[str, int]:
        return dict(self._op_counts)

    def cardinal(self, x: int) -> CardinalRecord:
        if x < 0 or x > self.limit_N:
            raise IndexError(f"X={x} outside Space #1 [0, {self.limit_N}]")
        self._op_counts["space1_cardinal_reads"] += 1
        vals = struct.unpack_from(CARDINAL_FMT, self._mm_card, x * CARDINAL_SIZE)
        return CardinalRecord(*vals)

    def complex_rec(self, x: int) -> ComplexRecord:
        if x < 0 or x > self.limit_N:
            raise IndexError(f"X={x} outside Space #2 [0, {self.limit_N}]")
        self._op_counts["space2_complex_reads"] += 1
        vals = struct.unpack_from(COMPLEX_FMT, self._mm_comp, x * COMPLEX_SIZE)
        return ComplexRecord(*vals)

    def is_prime(self, x: int) -> bool:
        if x < 2 or x > self.limit_N:
            return False
        self._op_counts["space1_cardinal_reads"] += 1
        # flags byte is offset 64 + 10 = 74 inside the 80-byte record
        return (self._mm_card[x * CARDINAL_SIZE + 74] & 1) != 0

    def min_owner(self, x: int) -> int:
        if x < 0 or x > self.limit_N:
            raise IndexError(f"X={x} outside Space #1 [0, {self.limit_N}]")
        self._op_counts["space1_cardinal_reads"] += 1
        return struct.unpack_from("<I", self._mm_card, x * CARDINAL_SIZE + 4)[0]

    def gpf_of(self, x: int) -> int:
        if x < 0 or x > self.limit_N:
            raise IndexError(f"X={x} outside Space #1 [0, {self.limit_N}]")
        self._op_counts["space1_cardinal_reads"] += 1
        return struct.unpack_from("<I", self._mm_card, x * CARDINAL_SIZE + 12)[0]

    def prime_at(self, idx0: int) -> int:
        """0-based `nativePrimeAt idx0` from Space #1 `#171` Wave Bank (`prime_at(0) = 2`)."""
        if idx0 < 0 or idx0 >= self.prime_count:
            raise IndexError(f"prime index {idx0} outside [0, {self.prime_count})")
        self._op_counts["space1_prime_bank_reads"] += 1
        return struct.unpack_from("<I", self._mm_pbank, idx0 * 4)[0]

    def pi(self, x: int) -> int:
        """Exact `O(1)` prime-counting prefix `pi(x)` from Space #1."""
        if x < 0:
            return 0
        if x > self.limit_N:
            raise IndexError(f"X={x} outside Space #1 [0, {self.limit_N}]")
        self._op_counts["space1_prime_bank_reads"] += 1
        return struct.unpack_from("<I", self._mm_pi, x * 4)[0]

    def primes_in_range(self, lo: int, hi: int) -> List[int]:
        """Exact sorted primes in `[lo, hi]` pulled directly from `prime_bank.bin`."""
        if hi < 2 or hi < lo:
            return []
        lo_c = max(2, lo)
        hi_c = min(self.limit_N, hi)
        start_idx = self.pi(lo_c - 1)
        end_idx = self.pi(hi_c)
        cnt = end_idx - start_idx
        if cnt <= 0:
            return []
        self._op_counts["space1_prime_bank_reads"] += cnt
        return list(struct.unpack_from(f"<{cnt}I", self._mm_pbank, start_idx * 4))

    def factorize(self, x: int) -> List[Tuple[int, int]]:
        """Exact prime-power factorization `[(p_1, e_1), ...]` peeled in `O(log x)` from Space #1."""
        if x < 2:
            return []
        if x > self.limit_N:
            raise IndexError(f"X={x} outside Space #1 [0, {self.limit_N}]")
        out: List[Tuple[int, int]] = []
        cur = x
        while cur > 1:
            p = self.min_owner(cur)
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            out.append((p, e))
        return out

    def active_sqrt_owners(self, x: int) -> List[int]:
        """Exact square-root-active obstruction set `O(x) = {q prime : q^2 <= x, q | x}`."""
        if x < 4:
            return []
        return [p for p, _ in self.factorize(x) if p * p <= x]

    def internal_zero_pairs(self, x: int) -> List[Tuple[int, int]]:
        """Exact Layer-2 internal zero pairs `(d, x // d)` (`2 <= d < x, d | x`) from chunked binary store."""
        if x < 4 or x > self.limit_N:
            return []
        chunk_id = x // ZERO_CHUNK_SPAN
        if chunk_id not in self._zchunk_mmaps:
            cpath = self.s1_dir / "zero_events" / f"zero_pairs_chunk_{chunk_id:02d}.bin"
            fh = open(cpath, "rb")
            self._zchunk_files[chunk_id] = fh
            self._zchunk_mmaps[chunk_id] = mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ)
        off0, off1 = struct.unpack_from("<2Q", self._mm_zoff, x * 8)
        cnt = off1 - off0
        if cnt == 0:
            return []
        chunk_base_x = chunk_id * ZERO_CHUNK_SPAN
        chunk_base_off = struct.unpack_from("<Q", self._mm_zoff, chunk_base_x * 8)[0]
        rel_off = off0 - chunk_base_off
        mm = self._zchunk_mmaps[chunk_id]
        self._op_counts["space1_zero_event_reads"] += cnt
        raw = struct.unpack_from(f"<{2 * cnt}I", mm, rel_off * ZERO_PAIR_SIZE)
        return [(raw[2 * i], raw[2 * i + 1]) for i in range(cnt)]

    def composite_base_edepth(self, n: int, base_x: int) -> int:
        """Exact composite-base PrimeEX depth `min_{p | x} floor(v_p(n) / v_p(x))`."""
        if n < 1 or base_x < 2:
            raise ValueError("requires n >= 1 and base_x >= 2")
        f_x = self.factorize(base_x)
        f_n = dict(self.factorize(n))
        return min(f_n.get(p, 0) // fp for p, fp in f_x)

    def coprime_via_space(self, a: int, b: int) -> bool:
        """Coprimality check using Space #1 prime factors when in range, else recursive Bezout."""
        if a == 0 or b == 0:
            return abs(a + b) == 1
        if 1 <= a <= self.limit_N and 1 <= b <= self.limit_N:
            pa = {p for p, _ in self.factorize(a)}
            for p, _ in self.factorize(b):
                if p in pa:
                    return False
            return True
        return exact_common_divisor(a, b) == 1

    def open_allgaps_db(self) -> sqlite3.Connection:
        db_path = self.s2_dir / "allgaps_cache.sqlite"
        if not db_path.is_file():
            raise FileNotFoundError(f"allgaps SQLite cache missing at {db_path}")
        return sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)

    def iter_cardinal_range(self, lo: int, hi: int) -> Iterator[CardinalRecord]:
        for x in range(max(0, lo), min(self.limit_N, hi) + 1):
            yield self.cardinal(x)

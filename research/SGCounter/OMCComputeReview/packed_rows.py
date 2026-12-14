"""Physical paired OMC rows. Bit i is the offset (lo+i, y) about the given anchor."""

from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v4"))
import v4_common as eft


@dataclass(frozen=True)
class RowLattice:
    """Column HNF (period,0), (advance,step), valid on signed rows."""

    period: int
    advance: int
    step: int

    def __post_init__(self):
        if self.period < 1 or self.step < 1 or not 0 <= self.advance < self.period:
            raise ValueError("Expected a canonical full-rank column HNF")

    def phase(self, y):
        quot, rem = divmod(y, self.step)
        return None if rem else (self.advance * quot) % self.period


def divisor_lattice(ring, divisor):
    if ring == "gauss":
        clock = eft.FPSKRowClock.from_divisor(divisor)
        return RowLattice(clock.period, clock.slope * clock.row_step, clock.row_step)
    if ring != "eisen" or divisor == (0, 0):
        raise ValueError("Expected a nonzero Gaussian or Eisenstein divisor")
    a, b = divisor
    step, _, _ = eft._bezout_pos(a, b)
    u, v = a // step, b // step
    q = eft.eisen_norm((u, v))
    coprime, inverse, _ = eft._bezout_pos(v, q)
    assert coprime == 1
    lattice = RowLattice(step * q, step * ((u * inverse) % q), step)
    assert eft.b_pulse_eisen(divisor, (lattice.period, 0))
    assert eft.b_pulse_eisen(divisor, (lattice.advance, step))
    return lattice


def repeated_bits(period, first, width):
    """The clipped arithmetic progression first + k*period, 0 <= first < period."""
    if first >= width:
        return 0
    span = width - 1 - first
    if span < period:
        return 1 << first
    last = span - span % period
    return (((1 << (last + period)) - 1) // ((1 << period) - 1)) << first


class RowTemplates:
    """One phase-zero pattern per distinct period for a fixed physical width."""

    def __init__(self, width, lattices):
        if width < 0:
            raise ValueError("Negative row width")
        self.width = width
        self.clip = (1 << width) - 1
        self.pattern = {p: repeated_bits(p, 0, width) for p in {d.period for d in lattices}}


@dataclass(frozen=True)
class PairRow:
    anchor: tuple[int, int]
    y: int
    lo: int
    width: int

    def __post_init__(self):
        if self.width < 0:
            raise ValueError("Negative row width")

    def strike_start(self, lattice, arm):
        if arm not in (-1, 1):
            raise ValueError("Expected lower (-1) or upper (+1) arm")
        ax, ay = self.anchor
        phase = lattice.phase(ay + arm * self.y)
        return None if phase is None else (arm * (phase - ax) - self.lo) % lattice.period

    def hits(self, lattice, arm, templates=None):
        first = self.strike_start(lattice, arm)
        if first is None or first >= self.width:
            return 0
        if templates is None:
            return repeated_bits(lattice.period, first, self.width)
        if templates.width != self.width:
            raise ValueError("Template width must match the physical row")
        return (templates.pattern[lattice.period] << first) & templates.clip

    def disk(self, cross, arm, bound):
        """Endpoint norm <= bound. cross is 0 for Gaussian, 1 for Eisenstein."""
        ax, ay = self.anchor
        endpoint_y = ay + arm * self.y
        center = cross * endpoint_y
        discriminant = 4 * bound - (4 - cross * cross) * endpoint_y ** 2
        if discriminant < 0:
            return 0
        root = isqrt(discriminant)
        left, right = (center - root + 1) // 2, (center + root) // 2
        if arm == 1:
            left, right = left - ax, right - ax
        else:
            left, right = ax - right, ax - left
        start, end = max(0, left - self.lo), min(self.width, right - self.lo + 1)
        return ((1 << (end - start)) - 1) << start if start < end else 0


def paired_ledger(row, cross, bound, sources):
    """Sources are distinct primary primes in (norm, coordinates) order."""
    arms = (-1, 1)
    valid = (1 << row.width) - 1
    for arm in arms:
        valid &= row.disk(cross, arm, bound) & ~row.disk(cross, arm, 1)
    blocked = [0, 0]
    seen_pair = 0
    planes = {}
    for source, norm, lattice in sources:
        raw, proper, onset, owner = [], [], [], []
        for i, arm in enumerate(arms):
            hit = valid & row.hits(lattice, arm)
            strict = hit & ~row.disk(cross, arm, norm)
            small = hit & ~row.disk(cross, arm, norm * norm - 1)
            raw.append(hit)
            proper.append(strict)
            onset.append(small)
            owner.append(small & ~blocked[i])
            blocked[i] |= small
        stage = proper[0] | proper[1]
        planes[source] = dict(raw=raw, proper=proper, onset=onset, owner=owner,
                              pair_first=stage & ~seen_pair)
        seen_pair |= stage
    lower, upper = blocked
    cells = (valid & ~(lower | upper), lower & ~upper, upper & ~lower, lower & upper)
    return valid, cells, planes

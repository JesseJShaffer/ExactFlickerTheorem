"""Build F3 and F4 from unit-rail divisor prices inside the W2 source room."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import subprocess
import sys


SCALES = (16384, 32768, 65536, 131072, 262144)
WHEELS = (2, 6, 30, 210, 2310, 30030, 510510)
STRICT_MODULI = (1, 4, 8, 12, 24, 72, 720)
SCHEMA = ['r', 'supply', 'max_divisor', 'simple_cost', 'pair_cost', 'star_cost',
          'max_tree_cost', 'simple_first_cover', 'pair_first_cover', 'star_first_cover',
          'max_tree_first_cover', 'tree_comparisons', 'tree_edge_improvements']


def as_fraction(a, b):
    f = Fraction(a, b)
    return [f.numerator, f.denominator]


def ticks(a, b):
    return [(a << 144) // b, -(-(a << 144) // b)]


def pack_cell(key, rails):
    n, w, m, conditioned, horizon = key
    period = math.lcm(w, m)
    units = [r for r in range(m) if math.gcd(r, m) == 1]
    assert [row[0] for row in rails] == units
    assert all(0 <= r < m and md <= horizon for r, supply, md, *rest in rails)
    dmax = max(row[2] for row in rails)
    mode = 'conditioned' if conditioned else 'strict_raw'
    for row in rails:
        assert 0 <= row[6] <= row[5] <= row[4] <= row[3]
    floors = [max(0, row[1] - row[5]) for row in rails]
    parts = [sum(f for f, row in zip(floors, rails) if row[0] % 4 == r) for r in (1, 3)]
    if m > 1:
        assert sum(parts) == sum(floors)
    den = (n*n + 2*n)**2
    cell = dict(N=n, W=w, M=m, track=mode, divisor_horizon=horizon,
                max_period=dmax if conditioned else dmax*period,
                full_raw_max_period=dmax*period, rail_rows=rails, prime_floor_total=sum(floors),
                lane_floors=parts if m > 1 else None, tick_denominator_bits=144,
                lane_mass_lower=[as_fraction(x, den) for x in parts] if m>1 else None,
                lane_mass_floor_ticks=[ticks(x, den) for x in parts] if m>1 else None,
                combined_mass_lower=as_fraction(sum(floors), den),
                final_surviving_source=max(((row[9] or n+1) for row in rails if row[1]),default=0),
                mst_compared=bool(conditioned and n <= 65536))
    assert cell['max_period'] <= 2*n
    if not cell['mst_compared']:
        cell['max_tree_columns'] = 'copy of star; no Kruskal claim in this cell'
    if m == 1:
        cell['chiral_status'] = 'unsigned carrier; compare independent M=4 cell for chiral bounds'
    if not horizon:
        cell['admitted_prices'] = 'none; supply is the minimum complete-tile/partial-span bound, owner caps use maximum span'
    return cell


def run(dest):
    src = Path(__file__).resolve().parent
    with TemporaryDirectory() as td:
        exe = str(Path(td) / 'packing')
        subprocess.run(['g++', '-O3', '-std=c++17', str(src/'packing.cpp'), '-o', exe], check=True)
        cells = {}
        with subprocess.Popen([exe], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                n, w, m, r, mode, goal, horizon, maxd, *costs = map(int, line.split())
                key = (n, w, m, mode, horizon)
                cells.setdefault(key, []).append([r, goal, maxd, *costs])
            if proc.wait():
                raise RuntimeError('C++ packing failed')
    result = [pack_cell(key, rails) for key, rails in sorted(cells.items())]
    for f, mode in [('F3', 'conditioned'), ('F4', 'strict_raw')]:
        rows = [c for c in result if c['track'] == mode]
        out = dict(evidence_class='PROSPECTIVE_SEALED', target_label_queries=0, track=mode,
                   charge='disjoint least-Pven owner; native nonnegative Catalan lanes',
                   source_horizon=('divisor <= 2N' if mode=='conditioned' else 'divisor*lcm(W,M) <= 2N'),
                   effective_max_period=('conditioned divisor horizon; full_raw_max_period is separately exposed'
                   if mode=='conditioned' else 'physical raw period'),
                   square_cutoff='N = isqrt(N*N+2*N)', raw_labels_opened=False,
                   rail_schema=SCHEMA, cells=rows,
                   cutoff_definition='first source allowing full coverage; N+1 denotes a surviving floor at full cutoff')
        if mode == 'strict_raw':
            keys = {(c['N'], c['W'], c['M']) for c in rows}
            out['ineligible'] = []
            effective = {(c['N'],c['W'],c['M']):c for c in rows}
            for n in SCALES:
                for w in WHEELS:
                    for m in STRICT_MODULI:
                        if (n,w,m) in keys:
                            continue
                        augmented=w
                        for p in (2,3,5):
                            if m%p==0 and augmented%p:
                                augmented*=p
                        assert math.lcm(w,m)==math.lcm(augmented,m)
                        # Off-unit m-rails contain exclusively composites since N>N_mod_primes.
                        # On each unit rail, changing W to augmented leaves the full physical set equal.
                        cell=dict(effective[n,augmented,m])
                        cell.update(W=w,effective_wheel=augmented,
                                    nonunit_rails='0 prime capacity; common factor with M <= 5',
                                    reduction='unit rail implies coprime to rad(M); raw lcm period unchanged')
                        out['ineligible'].append([n,w,m,'direct radical-locked shortcut rejected; exact prime-support reduction applied',augmented])
                        out['cells'].append(cell)
            out['cells'].sort(key=lambda c:(c['N'],c['W'],c['M']))
            assert len(out['cells'])==245
        else:
            assert len(rows) == 325
            out['mst'] = dict(tested_cells=sum(c['mst_compared'] for c in rows),
                              insertion_comparisons=sum(r[11] for c in rows for r in c['rail_rows']),
                              insertions_with_stronger_tree=sum(r[12] for c in rows for r in c['rail_rows']),
                              improved_rail_capacities=sum(r[6]<r[5] for c in rows if c['mst_compared'] for r in c['rail_rows']),
                              improved_rail_first_cover=sum(r[10]!=r[9] for c in rows if c['mst_compared'] for r in c['rail_rows']),
                              improved_rail_floors=sum(max(0,r[1]-r[6])>max(0,r[1]-r[5])
                                                       for c in rows if c['mst_compared'] for r in c['rail_rows']))
        dest.mkdir(parents=True, exist_ok=True)
        (dest/(f+'.json')).write_text(json.dumps(out, sort_keys=True, separators=(',',':'))+'\n')


if __name__ == '__main__':
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'forecasts')

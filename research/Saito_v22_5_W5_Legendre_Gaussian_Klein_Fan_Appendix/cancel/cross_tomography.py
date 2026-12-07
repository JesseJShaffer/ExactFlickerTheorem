"""Optional independent equality check with the completed W5(b) physical census."""
from pathlib import Path
import csv,gzip,json

here=Path(__file__).resolve().parent
rows=json.loads((here/'cancellation.json').read_bytes())['rows']
want={r['N']:r['by_mask'] for r in rows};checked=set()
with gzip.open(here.parent/'b/tomography_by_shell.csv.gz','rt') as stream:
    table=csv.reader(stream);columns=next(table);idx={k:columns.index(k) for k in ('J','P-A','P2_plus_plus','P2_minus_minus')}
    end=columns.index('rank_0')
    for r in table:
        n=int(r[0]);
        if n not in want:continue
        j=r[idx['J']];label='Wplus' if j=='-1' else 'J'+j
        expected=want[n][label]['physical'];key=(n,label)
        assert key not in checked;checked.add(key)
        assert sum(map(int,r[2:end]))==expected['population']
        assert int(r[idx['P-A']])==expected['physical_prime']
        assert int(r[idx['P2_minus_minus']])==expected['both_inert_P2']
        assert int(r[idx['P2_plus_plus']])+int(r[idx['P2_minus_minus']])==expected['physical_P2']
assert len(checked)==len(rows)*6
print('W5 independent tomography parity:',len(checked),'mask cells matched for population, primes, and both semiprime signatures.')

"""Exercise the real W2 verifier on an undamaged witness and a one-unit numerator error."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[2]
EXTRA = Path('selberg_w2/primal_extra')
CASE = '16384_1_buf1'
VECTOR = EXTRA / 'verified_vectors' / f'{CASE}.dat'
SEED = EXTRA / 'basis_seeds' / f'{CASE}.dat'
BOUND = EXTRA / 'bounds' / f'{CASE}.json'
MARGINAL_CHECK = 'assert all(marks[i]==int(rhs[i])*xd for i in slots)'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    original = (ROOT / VECTOR).read_bytes()
    expected = (ROOT / BOUND).read_bytes()
    record = json.loads(expected)
    heads = json.loads((ROOT / SEED).read_bytes())['h']
    paths = [VECTOR, SEED, EXTRA / 'tight.py', Path('selberg_w2/exact.py'),
             Path('selberg_w2/majorant.py'), Path('selberg_w2/basis.py'),
             Path('collar/exact_solve.cpp')]

    with tempfile.TemporaryDirectory(prefix='saito17_mutation_') as temp:
        room = Path(temp)
        cache = room / 'private_cache'
        cache.mkdir()
        for path in paths:
            dest = room / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, dest)
        env = dict(os.environ, TMPDIR=str(cache), TMP=str(cache), TEMP=str(cache),
                   XDG_CACHE_HOME=str(cache), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
                   PYTHONOPTIMIZE='0', PYTHONDONTWRITEBYTECODE='1')
        cmd = [sys.executable, '-B', str(room / EXTRA / 'tight.py'), '--N', '16384', '--base', '1']
        baseline = subprocess.run(cmd, cwd=room, env=env, capture_output=True, text=True, check=True)
        assert (room / BOUND).read_bytes() == expected
        (room / BOUND).unlink()

        fields = zlib.decompress(original).decode('ascii').splitlines()
        denominator = int(fields[0], 16)
        numerators = [int(x, 16) for x in fields[1].split()]
        assert heads[0] == 2 and numerators[0] > 0 and len(numerators) == len(heads)
        numerators[0] += 1
        fields[1] = ' '.join(format(x, 'x') for x in numerators)
        corrupted = zlib.compress(('\n'.join(fields) + '\n').encode('ascii'), 6)
        (room / VECTOR).write_bytes(corrupted)

        # Only divisors of the modified head can see the change.
        bad_rows = []
        for d in (1, 2):
            marked = sum(x for h, x in zip(heads, numerators) if h % d == 0)
            q = 32768
            l = 16384 ** 2
            required = (l + q) // d - l // d
            excess = marked - required * denominator
            assert excess == 1
            bad_rows.append({'D': d, 'required_raw_count': required, 'excess_numerator': excess})
        rejected = subprocess.run(cmd, cwd=room, env=env, capture_output=True, text=True)
        # Check the failing verifier expression, independent of temporary paths and line numbers.
        trace = rejected.stderr.splitlines()
        assert rejected.returncode == 1 and trace[-1] == 'AssertionError'
        assert any(line.strip() == MARGINAL_CHECK for line in trace[-4:])
        assert not (room / BOUND).exists()

    assert (ROOT / VECTOR).read_bytes() == original and (ROOT / BOUND).read_bytes() == expected
    result = {'evidence_class': 'CERTIFIED_FINITE', 'N': 16384, 'base': 1, 'collar': 'buf1',
              'head': 2, 'numerator_increment': 1, 'common_denominator_bits': denominator.bit_length(),
              'regenerated_profiles': record['total_profiles'], 'verified_raw_equalities': record['full_required_primal_equalities'],
              'baseline_verifier_exit': baseline.returncode, 'corrupted_verifier_exit': rejected.returncode,
              'baseline_receipt_sha256': digest(expected), 'original_vector_sha256': digest(original),
              'corrupted_vector_sha256': digest(corrupted), 'corrupted_marginal_rows': bad_rows,
              'rejection': 'raw divisor marginal equality', 'corrupted_bound_emitted': False,
              'baseline_bound_ticks_2^-66': [record['lower_tick66'], record['upper_tick66']]}
    (ROOT / 'receipts/selberg_mutation.json').write_text(json.dumps(result, sort_keys=True, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()

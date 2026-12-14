"""Check the adjacent fixed-credit reversal, or rediscover it by bisection."""
import argparse
import json
from math import isqrt
from pathlib import Path
import shutil
import subprocess
import tempfile

from run import S, log_table

HERE = Path(__file__).resolve().parent
SEARCH_BAND = (64_000_000, 128_000_000)


def certify(indices, discover):
    compiler = shutil.which('g++') or shutil.which('clang++')
    if not compiler:
        raise RuntimeError('C++17 compiler required for the threshold census')
    ticks = {}
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / 'threshold'
        subprocess.run([compiler, '-O3', '-std=c++17', str(HERE / 'census.cpp'),
                        '-o', exe], check=True)
        with subprocess.Popen([exe, 'threshold-only'], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True) as proc:
            proc.stdin.write(''.join(f'{a} {b}\n' for a,b in log_table()))

            def probe(n):
                if n not in ticks:
                    cutoff = isqrt(isqrt(isqrt(n**9)))
                    proc.stdin.write(f'{n} {cutoff}\n')
                    proc.stdin.flush()
                    index, lo, hi = map(int, proc.stdout.readline().split())
                    assert index == n and lo <= hi
                    ticks[n] = [lo, hi]
                return ticks[n]

            if discover:
                left, right = SEARCH_BAND
                assert probe(left)[0] > 0 and probe(right)[1] < 0
                while right - left > 1:
                    middle = (left + right) // 2
                    lo, hi = probe(middle)
                    if lo > 0:
                        left = middle
                    elif hi < 0:
                        right = middle
                    else:
                        raise RuntimeError(f'Increase log precision at shell {middle}')
            else:
                left, right = indices
            assert right == left + 1 and SEARCH_BAND[0] <= left < right <= SEARCH_BAND[1]
            assert probe(left)[0] > 0 and probe(right)[1] < 0
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError('Threshold census failed')
    return dict(log_tick_denominator=S, initial_interval=list(SEARCH_BAND),
                adjacent=[left, right],
                witness=[dict(n=n, raw_interval_ticks=ticks[n]) for n in (left, right)])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--discover', action='store_true',
                        help='Redo the entire sign bisection instead of testing its two endpoints')
    args = parser.parse_args()
    expected = json.loads((HERE / 'crossing.json').read_text())
    assert certify(expected['adjacent'], args.discover) == expected
    print('Adjacent signed L(n;16) crossing verified:', expected['adjacent'], flush=True)


if __name__ == '__main__':
    main()

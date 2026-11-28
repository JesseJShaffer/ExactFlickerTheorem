"""Prove every factor on the narrow sheets from 2 upwards using Lucas' criterion."""
from collections import Counter
from hashlib import sha256
from math import gcd, prod
import subprocess

from native23 import WORK, receipt


def prove(sheets):
    required = set.union(*sheets)
    pending = required - {2}
    predecessors = {}
    while pending:
        todo = sorted(pending)
        dependencies = set()
        for start in range(0, len(todo), 4096):
            batch = todo[start:start + 4096]
            payload = ''.join(f'{p-1}\n' for p in batch).encode()
            lines = subprocess.check_output(['factor'], input=payload).splitlines()
            assert len(lines) == len(batch)
            for p, line in zip(batch, lines):
                value, tail = line.split(b':')
                factors = tuple(map(int, tail.split()))
                assert int(value) == p-1 == prod(factors)
                assert all(2 <= q < p for q in factors)
                predecessors[p] = tuple(sorted(set(factors)))
                dependencies.update(factors)
        pending = dependencies - predecessors.keys() - {2}
    proven = {2}
    digest = sha256(b'2\n')
    witnesses = Counter()
    for p, divisors in sorted(predecessors.items()):
        assert all(q in proven for q in divisors)
        for g in range(2, min(p, 10000)):
            if pow(g, p-1, p) == 1 and all(gcd(pow(g, (p-1)//q, p)-1, p) == 1 for q in divisors):
                proven.add(p)
                digest.update(f'{p} {g} {" ".join(map(str, divisors))}\n'.encode())
                witnesses[g] += 1
                break
        else:
            raise ArithmeticError(f'No checked generator for {p}')
    assert required <= proven
    return dict(by_level=[len(sheet) for sheet in sheets], distinct=len(required),
                nodes=len(proven), above_64_bits=sum(p>=2**64 for p in required),
                max_required=max(required), maximum_generator=max(witnesses), dag_sha256=digest.hexdigest())


if __name__ == '__main__':
    sheets = [set(map(int,(WORK/f'narrow{n}_factors.txt').read_text().splitlines())) for n in (23,24,25)]
    receipt('factor_cert23', prove(sheets))

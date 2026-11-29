"""Replay the Batch 21 cofactor controls through the full-shell native predictor."""
from hashlib import sha256
import json
import subprocess

from common22 import HOME_DIR, PREVIOUS, build, receipt, sources

ANCHORS = (210, 840, 2310, 4620, 30030, 60060)
SHELLS = (10**7, 10**8, 10**9, 10**10)
WIDTH = 1155


def compare(src, gaps, old):
    s = old['S']
    output = subprocess.check_output([str(src), str(s), '0', str(WIDTH), str(gaps)])
    expected = {(int(a), j):(v['owner'][j],v['capped'][j]) for a,v in old['charts'].items() for j in (0,1)}
    cells = []
    for line in output.decode('ascii').splitlines():
        fields = line.split()
        if fields[0] == 'O':
            continue
        if fields[0] != 'A':
            raise ValueError(f'Unexpected native record {line}')
        a, lane, tiles, p, f2, f4, *_ = map(int, fields[1:])
        ref = expected.pop((a,lane))
        if (p,f2) != ref or not 0<=f2<=f4<=p or not tiles:
            raise ValueError(f'Historical mismatch {(s,a,lane,p,f2,ref)}')
        cells.append([a,1+2*lane,p,f2,f4,tiles])
    if expected or [(a,r) for a,r,*_ in cells] != [(a,r) for a in ANCHORS for r in (1,3)]:
        raise ValueError('Incomplete chart or historical reference')
    return dict(s=s,first=s*s+1,last=s*s+2*WIDTH-1,cells=cells,
                native_stdout_sha256=sha256(output).hexdigest())


def main():
    path=PREVIOUS/'cofactor.json'
    ref=path.read_bytes()
    old=json.loads(ref)
    if tuple(v['S'] for v in old) != SHELLS:
        raise ValueError('Unexpected historical shell set')
    exe=build('legendre22')
    gap_stream=sources()
    rows=[compare(exe,gap_stream,row) for row in old]
    receipt('legacy22',dict(width=WIDTH,cell_fields=['anchor','mod4','proven_prime_count',
            'two_z_floor','four_z_floor_batch22','physical_tiles'],compared_fields=[2,3],
            historical_source='../Codex_GapPlacement_Batch21/cofactor.json',
            historical_sha256=sha256(ref).hexdigest(),
            predictor_sha256=sha256((HOME_DIR/'legendre22.cpp').read_bytes()).hexdigest(),
            rows=rows))


if __name__=='__main__':
    main()

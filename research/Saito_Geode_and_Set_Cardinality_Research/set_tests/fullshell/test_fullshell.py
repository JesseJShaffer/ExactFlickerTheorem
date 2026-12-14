from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json, tempfile
from full_shell import build, enclose, prefix_counts

HERE=Path(__file__).resolve().parent

def replay():
    reference=json.loads((HERE.parent/'reference/legacy_shell_counts.json').read_text())
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'prime_rank'
        build(exe)
        results=[]
        for n in [*map(int,reference),1000000]:
            r=enclose(n,Fraction(9,8),exe)
            if str(n) in reference:
                old=reference[str(n)]
                assert old['half_window_counts_sha256']==r['half_window_counts_sha256']
                for key,(lo,hi) in old['D_over_N_millionths'].items():
                    a,b=r['D_over_N_millionths'][key]
                    assert max(a,lo)<=min(b,hi)
            results.append(r)
        assert enclose(4000,Fraction(9,8))==results[1]
        for n,beta in [(13,Fraction(8,7)),(47,Fraction(7,6)),(1000,Fraction(9,8))]:
            assert enclose(n,beta)==enclose(n,beta,exe)
    # Direct primality is an independent small-test oracle only.
    from math import isqrt
    for x in range(1,120):
        count=prefix_counts(x)
        prime_set={p for p in range(2,x+1) if all(p%d for d in range(2,isqrt(p)+1))}
        for j in range(1,x+2):
            assert count(j)==sum(p<=x//j for p in prime_set)
    return {'rows':results,'regression':'all six physical half-window count digests match; every original weighted enclosure overlaps the new enclosure','backends':'C++ and arbitrary-integer Python comparison at multiple indices and cutoffs'}

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    out=json.dumps(replay(),indent=2)+'\n'
    if a.output:
        a.output.write_text(out)
    else:
        assert out==(HERE/'fullshell_receipt.json').read_text()
    print("Whole-shell ranks, backends and discrepancy enclosures passed.")

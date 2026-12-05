"""Independently check the fixed-bank optimum via both Boolean zeta transforms."""
import argparse
from pathlib import Path
import sys


def verify(bank, primes, bound):
    ws, jordan = [1], [1]
    for p in primes:
        ws += [d*p for d in ws]
        jordan += [j*(p*p-1) for j in jordan]
    period = bank['period']
    denominator = bank['denominator']
    n = {int(d):value for d,value in bank['numerators'].items()}
    assert len(n) == len(ws) and set(n)==set(ws)
    z = [n[d]*(period//d) for d in ws]
    for i in range(len(primes)):
        bit = 1 << i
        for m in range(len(z)):
            if not m&bit:
                z[m] += z[m|bit]
    assert z[0] == 0
    gradient = [0]+[j*zval for j,zval in zip(jordan[1:],z[1:])]
    for i in range(len(primes)):
        bit = 1 << i
        for m in range(len(z)):
            if m&bit:
                gradient[m] += gradient[m^bit]
    # Variation between any two unpinned x_d=b_d/d leaves sum x_d unchanged.
    free = [gradient[m] for m,d in enumerate(ws) if d>=bank['first_jump']]
    assert len(set(free)) == 1 and all(n[d] == denominator*((-1)**m.bit_count())
                                        for m,d in enumerate(ws) if d < bank['first_jump'])
    # Check physical breakpoint inclusions and full turns directly at selected addresses.
    points = {0,1,period-1,period,period+1}
    for d in (ws[len(ws)//17],ws[len(ws)//8],ws[len(ws)//5],ws[-3]):
        points.update([d-1,d,d+1,period+d-1,period+d,period+d+1])
    for t in points:
        h = sum(c*(t//d) for d,c in n.items())
        assert bound['numerator_lower'] <= h <= bound['numerator_upper']
    return len(free),len(points)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--replay',type=Path,required=True)
    args = ap.parse_args()
    sys.path.insert(0,str(args.replay.resolve()))
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'blocks'))
    from crest_schur import bareiss, log_prime
    from schur_lattice import lattice_bank
    from crest_fibers import envelope
    from set_wave import primes_to
    for last in (23,29,31,37,53):
        ps = primes_to(last)
        next_prime = next(p for p in primes_to(2*last) if p>last)
        model = lattice_bank(ps,next_prime,bareiss,log_prime)
        free,pts = verify(model,ps,envelope(model,30))
        print(last,'head:',len(model['numerators']),'coefficients,',free,
              'equal free gradients and',pts,'physical boundary points.')


if __name__ == '__main__':
    main()

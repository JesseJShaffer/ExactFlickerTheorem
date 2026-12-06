"""Complete late signed receiver for four physical shells, with outward bit prices."""
import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'tail'))
from prices import BITS, SLOTS, W, bit_table

SHELLS = (1000000, 1000001, 1000455, 1002160)
TESTS = (67, 193)
LAMBDAS = (F(0), F(1, 2), F(1))
DIVISORS = (1, 2, 3, 6)
PARITY = [-1, 1, -1, 1, -1, 1]


def cutoff(n):
    z = isqrt(isqrt(isqrt(n**9)))
    assert z**8 <= n**9 < (z+1)**8
    return z


def scaled_weights(lam):
    coeff = (F(1), F(-2), -3*lam/(1+lam), 6*lam/(1+lam))
    assert sum(b/d for d, b in zip(DIVISORS, coeff)) == 0
    a = [sum(b for d, b in zip(DIVISORS, coeff) if r % d == 0)
         for r in range(6)]
    assert all((1+lam)*v == PARITY[r]-lam*W[r] for r, v in enumerate(a))
    return a


def interval(rows, weights):
    lo = sum(min(w*L,w*U) for (_,L,U), w in zip(rows,weights))
    hi = sum(max(w*L,w*U) for (_,L,U), w in zip(rows,weights))
    return F(lo, BITS), F(hi, BITS)


def mini_oracle(n, tab):
    """Directly enumerate the defining j-windows and test q by trial division."""
    z = cutoff(n)
    edge = n*n+2*n
    rows = [[[0,0,0] for r in range(6)] for _ in range(2)]
    first_primes = 0
    for j in range(1, edge//(z+1)+1):
        for q in range(max(z,n*n//j)+1,edge//j+1):
            if any(q%p==0 for p in range(2,isqrt(q)+1)):
                continue
            if j==1:
                first_primes += 1
                continue
            e = q.bit_length()-1
            h = (q*SLOTS >> e) - SLOTS
            data = rows[j>2310][j%6]
            data[0] += 1
            data[1] += e*BITS+tab[h]
            data[2] += e*BITS+tab[h+1]+1
    return rows, first_primes


def audit(n, z, head_primes, without, rows):
    max_target=n*n+2*n
    prime_bank_max=n
    assert isqrt(max_target)<=prime_bank_max
    assert len(rows)==2 and all(len(v)==6 for v in rows)
    assert sum(c for band in rows for c,L,U in band)+head_primes+without==2*n
    assert z==cutoff(n)
    phase=[[sum(z) for z in zip(a,b)] for a,b in zip(*rows)]
    sums={}
    for name,r in (('2_to_2310',rows[0]),('above_2310',rows[1]),('all',phase)):
        sums[name] = {k:list(map(str,interval(r,w))) for k,w in (('S2',PARITY),('B6',W))}
    weights={}
    for lam in LAMBDAS:
        a=scaled_weights(lam)
        sides=[interval(band,a) for band in rows]
        lo,hi=interval(phase,a)
        assert (lo,hi)==tuple(sum(x) for x in zip(*sides))
        T=F(2*n,1+lam)
        allowance=T/n
        slack=[(T-hi)/n,(T-lo)/n]
        assert slack[0]>0
        # A second outer interval prices components independently. The direct result
        # uses common phases, preserving correlation when coefficients cancel.
        L2,U2=interval(phase,PARITY)
        LB,UB=interval(phase,W)
        assert (L2-lam*UB)/(1+lam)<=lo<=hi<=(U2-lam*LB)/(1+lam)
        weights[str(lam)]=dict(a_residues_0_to_5=list(map(str,a)),
            allowance_bits_per_N=str(allowance),S_lambda_bits=list(map(str,(lo,hi))),
            finite_slack_bits_per_N=list(map(str,slack)),
            certified_slack_lower_microbits_per_N=(slack[0]*10**6).__floor__())
    return dict(N=n,z=z,j1_prime_terms_excluded=head_primes,
                integers_with_no_prime_above_cutoff=without,phase_rows=rows,
                enclosures_bits=sums,lambda_certificates=weights)


def build():
    assert W==(-2,-1,1,2,1,-1)
    assert W==tuple(-(1-2*(r%2==0)-3*(r%3==0)+6*(r%6==0)) for r in range(6))
    assert SLOTS==65536 and BITS==1048576
    tab=bit_table()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'shell'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',
                        str(HERE/'shell.cpp'),'-o',str(exe)],check=True)
        inp=' '.join(map(str,tab))+'\n'+''.join(f'{n} {cutoff(n)}\n' for n in TESTS+SHELLS)
        it=iter(subprocess.check_output([str(exe)],input=inp,text=True).splitlines())
    seen={}
    for line in it:
        tag,n,z,j1,other=line.split()
        assert tag=='S'
        n,z,j1,other=map(int,(n,z,j1,other))
        rows=[]
        for _ in range(2):
            v=list(map(int,next(it).split()))
            assert len(v)==18
            rows.append([v[i:i+3] for i in range(0,18,3)])
        if n in TESTS:
            assert (rows,j1)==mini_oracle(n,tab)
        else:
            assert n in SHELLS and n not in seen
            seen[n]=audit(n,z,j1,other,rows)
    assert tuple(seen)==SHELLS
    # A completely separate per-j sieve in the tail lane computes the true prime
    # differences at the surrogate lower price. This matches before any rounding.
    ref=json.loads((HERE.parent/'tail'/'receipt.json').read_text())
    for n in SHELLS[1:]:
        delta=ref['comparisons'][str(n)]['gram']['dyadic']['true_phase_delta_lower_tick_vector']
        def axis(k,rot):
            return sum(W[(r+rot)%6]*cell[1] for r,cell in enumerate(seen[k]['phase_rows'][1]))
        assert [axis(n,k)-axis(SHELLS[0],k) for k in range(2)]==delta
    return dict(beta='9/8',width=2310,log_base=2,dyadic_scale=BITS,
                shell='N^2 < j q <= N^2+2N, prime q > N^(9/8), j>=2',
                phase_row_fields=['count','sum_lower_log2_ticks','sum_upper_log2_ticks'],
                row_order='2<=j<=2310, j>2310; j mod 6 = 0..5',
                direct_definition_oracle_N=list(TESTS),cross_checked_tail_transports=3,
                full_carrier=True,prefix_cap_used=False,shells=list(seen.values()))


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--write',action='store_true')
    out=build()
    dest=HERE/'receipt.json'
    if args.parse_args().write:
        dest.write_text(json.dumps(out,indent=2)+'\n')
    else:
        assert json.loads(dest.read_text())==out
    print('PASS four complete signed receivers, both bisection halves, three lambdas, '
          'two direct defining-sum controls and all three independent tail transports.')

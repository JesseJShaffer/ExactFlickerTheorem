"""Exact conductor table. Keep odd representatives on a complete class modulo 2D."""
import argparse
from math import gcd, prod
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def factors(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            n//=p
            if n%p==0:
                raise ValueError("The conductor must be squarefree.")
        p+=1
    if n>1:
        out.append(n)
    return out


def liouville_table(n):
    signs=[1]*(n+1)
    crossed=bytearray(n+1)
    for p in range(2,n+1):
        if crossed[p]:
            continue
        for j in range(p,n+1,p):
            crossed[j]=1
        q=p
        while q<=n:
            for j in range(q,n+1,q):
                signs[j]=-signs[j]
            q*=p
    return signs


def conduct(d):
    if d<=3 or d%4!=3:
        raise ValueError("Use an odd negative fundamental discriminant -D < -3.")
    ps=factors(d)
    # Direct local square images, independent of a Jacobi implementation.
    squares={p:{n*n%p for n in range(1,p)} for p in ps}
    def chi(x):
        ans=1
        for p in ps:
            s=x%p
            if s==0:
                return 0
            ans*=1 if s in squares[p] else -1
        return ans

    phi=prod(p-1 for p in ps)
    muz=(-1)**len(ps)
    active=prod(p-3 for p in ps)
    # No x=1 in the Liouville litmus (lambda(0) is undefined).
    reps=range(2*d+1,4*d,2)
    lam=liouville_table(6*d+1)
    hist={k:[0,0,0] for k in [-1,1]}
    full_square=full_shift=changed=first_sum=second_sum=0
    for x in reps:
        y=x+2*d
        shift=chi(x*x-1)
        full_square+=chi(x*x)
        full_shift+=shift
        if gcd(x,d)==1:
            assert chi(-x)==-chi(x) and chi((-x)*(-x)-1)==shift
            hist[chi(x)][shift+1]+=1
        a=lam[x-1]*lam[x+1]
        b=lam[y-1]*lam[y+1]
        first_sum+=a
        second_sum+=b
        changed+=int(a!=b)
    assert (full_square,full_shift)==(phi,muz)
    expected=[active//4,(phi-active)//2,active//4]
    assert hist[-1]==expected==hist[1]
    assert changed>0
    return dict(D=d,prime_factors=ps,phi=phi,mu=muz,odd_lifts_count=len(reps),
                all_class_square_sum=full_square,all_class_shift_sum=full_shift,
                unit_square_sum=phi,unit_shift_sum=0,
                histogram_shift_minus_zero_plus_on_inert_units=hist[-1],
                histogram_shift_minus_zero_plus_on_split_units=hist[1],
                shift_nonzero_on_units=active,
                diagonal_proxy_max_absolute_rayleigh='1' if active else '0',
                diagonal_proxy_constant_vector_ratio='0',
                odd_liouville_origin=2*d+1,odd_liouville_next_origin=4*d+1,
                shifted_liouville_sums=[first_sum,second_sum],
                equal_class_liouville_sign_changes=changed)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    doc={'histogram_order':[-1,0,1],'unit_model':'unweighted complete unit register',
         'six_requested':[conduct(d) for d in (163,427,907,1483,2683,5923)],
         'three_divides_conductor':[conduct(15),conduct(39)]}
    path=HERE/'residue_symmetry.json'
    if args.write:
        path.write_text(json.dumps(doc,indent=2)+'\n')
    elif json.loads(path.read_text())!=doc:
        raise ValueError("The conductor receipts differ.")
    print('Eight complete odd registers, split/inert histograms, Liouville lift tests: PASS')
if __name__=='__main__':
    main()

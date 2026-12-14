"""Prime order and exact species algorithms adapted from Saito v21.5 gap_certificate.py."""
from collections import Counter
from itertools import count
from math import gcd,prod
import subprocess
def prime_factors(numbers):
    process=subprocess.run(['factor'],input=''.join(f'{n}\n' for n in numbers),
                           capture_output=True,text=True,check=True)
    result={}
    for line in process.stdout.splitlines():
        n,fs=line.split(':')
        result[int(n)]=list(map(int,fs.split()))
    assert set(result)==set(numbers)
    return result


def rsc(ordered):
    R=S=C=1
    k=j0=ell=shared=b=0
    for p,e in Counter(ordered).items():
        if e==1:
            k+=1;R*=p
        elif e%2==0:
            j0+=1;b+=e//2;S*=p**(e//2)
        else:
            ell+=1;C*=p
            if e>3:
                depth=(e-3)//2;shared+=1;b+=depth;S*=p**depth
    assert R*S*S*C**3==prod(ordered) and gcd(R*C,S*C)==C
    if not j0 and not ell:lab='P-A' if k==1 else 'P-B'
    elif not k and not ell:lab=('SQ-A' if b==1 else 'SQ-B') if j0==1 else 'SQ/SQ'
    elif not k and not j0:
        lab=('C-A' if not shared else 'SQ-A/C-A' if b==1 else 'SQ-B/C-A') if ell==1 else 'C/C'
    elif k and j0 and not ell:lab='P/SQ'
    elif k and not j0 and ell:lab='P/C'
    elif not k and j0 and ell:lab='SQ/C'
    else:lab='P/SQ/C'
    return lab


def make_prime_certificates(nodes):
    nodes=set(nodes)
    fact={}
    while nodes:
        many=sorted(nodes-{2})
        partial=prime_factors([n-1 for n in many]) if many else {}
        more=set()
        for n in many:
            fact[n]=partial[n-1]
            more.update(fact[n])
        nodes=more-{2}-fact.keys()
    certs={}
    for n,factors in sorted(fact.items()):
        assert prod(factors)==n-1
        ws=[]
        for q in sorted(set(factors)):
            for a in count(2):
                if a>=n:raise ValueError(f'No order witness for n={n}, q={q}')
                if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1:
                    ws.append(a);break
        certs[str(n)]=[factors,ws]
    return certs


def verify_prime_certificates(certificates):
    valid={2}
    # The verified multiplicative orders force n-1 to divide r-1 for every prime r | n.
    for n,entry in sorted((int(k),v) for k,v in certificates.items()):
        factors,ws=entry
        assert n>2 and factors and prod(factors)==n-1 and set(factors)<=valid
        qs=sorted(set(factors));assert len(ws)==len(qs)
        for q,a in zip(qs,ws):
            assert 1<a<n and pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
        valid.add(n)
    return valid



NAMES=['Unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A','SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C']
def certify(p,q):
    assert p>=3 and p<q and p%2==q%2==1
    interior=prime_factors(list(range(p+2,q,2))) if p+2<q else {}
    cert=make_prime_certificates({p,q}|{f for fs in interior.values() for f in fs})
    counts=dict.fromkeys(NAMES,0)
    for fs in interior.values():counts[rsc(fs)]+=1
    v=dict(p=p,q=q,recursive_n_minus_one=cert,odd_interior=[interior[n] for n in range(p+2,q,2)],
           odd_species_counts=counts,even_interior_known_composite=(q-p)//2)
    verify(v)
    return v
def verify(v):
    p,q=v['p'],v['q'];valid=verify_prime_certificates(v['recursive_n_minus_one'])
    assert p in valid and q in valid and p<q and p%2==q%2==1
    rows=v['odd_interior'];assert len(rows)==(q-p)//2-1
    counts=dict.fromkeys(NAMES,0)
    for n,fs in zip(range(p+2,q,2),rows):
        assert len(fs)>=2 and prod(fs)==n and set(fs)<=valid
        counts[rsc(fs)]+=1
    assert counts==v['odd_species_counts'] and v['even_interior_known_composite']==(q-p)//2

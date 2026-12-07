"""Construct or verify exact first-incidence upper witnesses and their Exact Species census.

Construction uses GNU coreutils factor as a discovery aid. Verification uses
only Python's standard library, the certificate and optionally the suite ZIP.
"""
import argparse
from collections import Counter
from itertools import count
import json
from math import gcd, prod
from pathlib import Path
import sqlite3
import subprocess
from zipfile import ZipFile


def prime_factors(numbers):
    process=subprocess.run(['factor'],input=''.join(f'{n}\n' for n in numbers),
                           capture_output=True,text=True,check=True)
    result={}
    for line in process.stdout.splitlines():
        n,fs=line.split(':')
        result[int(n)]=list(map(int,fs.split()))
    assert set(result)==set(numbers)
    return result


def read_catalog(source):
    with ZipFile(source) as z, sqlite3.connect(':memory:') as db:
        db.executescript(z.read('allgaps.sql').decode())
        g=1586
        row=db.execute('SELECT startprime,isfirst,gapcert FROM gaps WHERE gapsize=?',(g,)).fetchone()
        previous=db.execute('SELECT gapsize,startprime FROM gaps WHERE gapsize<? AND ismax=1 ORDER BY gapsize DESC LIMIT 1',(g,)).fetchone()
        crossing=db.execute('SELECT gapsize,startprime FROM gaps WHERE gapsize>=? AND ismax=1 ORDER BY gapsize LIMIT 1',(g,)).fetchone()
    return g,int(row[0]),dict(isfirst=row[1],gapcert=row[2],previous_strict_record=list(map(int,previous)),
            first_strict_record_crossing=list(map(int,crossing)))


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


def build(source):
    g,p,catalog=read_catalog(source)
    starts=[p+t for t in range(2,g,2)]
    by_n=prime_factors(starts)
    nodes={p,p+g}
    for factors in by_n.values():nodes.update(factors)
    certs=make_prime_certificates(nodes)
    interior=[by_n[n] for n in starts]
    return dict(target_gap=g,upper_witness=p,right_endpoint=p+g,catalog=catalog,
                lower_bound_conditioned_on_catalog_record_chronology=sum(catalog['first_strict_record_crossing']),
                odd_interior_factorizations_in_offset_order=interior,recursive_n_minus_one_witnesses=certs,
                prime_certificate_count=len(certs)+1,odd_species_counts=dict(Counter(rsc(fs) for fs in interior)))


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


def verify(c,source=None):
    p=c['upper_witness'];g=c['target_gap']
    if source:
        ag,ap,ac=read_catalog(source);assert (ag,ap,ac)==(g,p,c['catalog'])
    valid=verify_prime_certificates(c['recursive_n_minus_one_witnesses'])
    assert len(valid)==c['prime_certificate_count']
    all_fs=c['odd_interior_factorizations_in_offset_order']
    starts=range(p+2,p+g,2)
    assert p in valid and p+g in valid and p+g==c['right_endpoint']
    assert len(starts)==len(all_fs) and all((x%2==1) for x in (p,p+g))
    for n,fs in zip(starts,all_fs):
        assert len(fs)>=2 and set(fs)<=valid and prod(fs)==n and fs==sorted(fs)
    assert c['odd_species_counts']==dict(Counter(rsc(fs) for fs in all_fs))
    cg,cp=c['catalog']['first_strict_record_crossing']
    assert c['catalog']['previous_strict_record'][0]<g<cg and cp+cg==c['lower_bound_conditioned_on_catalog_record_chronology']
    return dict(first_gap_start_upper=p,certified_right_endpoint=p+g,all_interior_odd_composites=len(starts),
                trivially_composite_even_interior=g-1-len(starts),unique_certified_primes=len(valid),
                exact_species_counts=c['odd_species_counts'],lower_bound_using_archived_record_chronology=cp+cg)


if __name__=='__main__':
    ar=argparse.ArgumentParser(description=__doc__)
    ar.add_argument('certificate',type=Path)
    ar.add_argument('--suite',type=Path)
    ar.add_argument('--build',action='store_true')
    args=ar.parse_args()
    if args.build:
        if not args.suite:ar.error('--suite is required for construction')
        args.certificate.write_text(json.dumps(build(args.suite),sort_keys=True,separators=(',',':'))+'\n')
    print(json.dumps(verify(json.loads(args.certificate.read_text()),args.suite),sort_keys=True))

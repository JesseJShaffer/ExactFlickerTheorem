"""Verify the first W=6 cube crossing from the authenticated Run 34 dense census."""
import csv
import gzip
import io
import json
import subprocess
from tempfile import TemporaryDirectory
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
from zipfile import ZipFile
import numpy as np
from guard import check, ROOT


def physical(n):
    w=6
    L=n*n
    H=2*n
    U=L+H
    sieve=bytearray([1])*(n+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((n-p*p)//p+1)
    least=np.zeros(H,dtype=np.int32)
    primes=[p for p in range(2,n+1)if sieve[p]]
    for p in reversed(primes):
        least[(-L-1)%p::p]=p
    x=np.arange(L+1,U+1,dtype=np.int64)
    select=(np.gcd(x,w)==1)&(least>0)
    values=least[select]
    C=len(values)
    if C==0:
        return dict(N=n,C=0)
    rank=(9*C+9)//10
    q=int(np.partition(values,rank-1)[rank-1])
    # Use an integer cubic threshold to avoid int32 or int64 cube overflow.
    a,b=0,1
    while b**3<=U:b*=2
    while b-a>1:
        t=(a+b)//2
        if t**3<=U:a=t
        else:b=t
    near=x[select][(values>q)&(values<=a)]
    bad=[]
    for value in near:
        m=int(value)
        p=int(least[m-L-1])
        co=m//p
        if any(co%r==0 for r in primes if p<=r<=isqrt(co)):
            bad.append(m)
    return dict(N=n,C=C,S=int(np.sum(values>a)),q90=q,q90_cube_minus_U=q**3-U,
                tail=int(np.sum(values>q)),equal=int(np.sum(values==q)),failures=len(bad),least=min(bad,default=0))


def third_factor_receipt():
    source = ROOT / 'post/third_factor.cpp'
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'third_factor'
        subprocess.run(['g++','-O3','-std=c++17',str(source),'-o',str(exe)],check=True)
        raw = subprocess.check_output([str(exe)])
    small = []
    large = []
    columns = 'W N C S q90 strict_tail equal_at_q failures least_failed_product'.split()
    for line in raw.splitlines():
        values = list(map(int,line.split()))
        row = dict(zip(columns,values))
        n = row['N']
        U = n*n+2*n
        if row['C']:
            q = row['q90']
            row['q90_cubed_minus_U'] = q**3-U
            assert (10*row['S']<=row['C'])==(q**3<=U)
            assert 10*row['strict_tail']<=row['C']<10*(row['strict_tail']+row['equal_at_q'])
        if row['W']==2:
            if row['C']:
                row['inclusive_failures'],row['least_inclusive_failure'] = values[9:]
            small.append(row)
        else:
            factors = values[9:]
            row['prime_factors'] = factors
            if factors:
                m=row['least_failed_product']
                assert prod(factors)==m and n*n<m<=U and min(factors)>q
                assert all(all(p%i for i in range(2,isqrt(p)+1))for p in factors)
            large.append(row)
    assert [r['N']for r in small]==list(range(1,1046))
    crossing=[r for r in small if r['C'] and r['q90_cubed_minus_U']<=0]
    early=[r for r in crossing if r['N']<322]
    assert [r['N']for r in early]==[6,18,70,79,93]
    assert next(r['N']for r in crossing if r['N']>=100)==322
    failures=[r for r in small if r['C'] and r['failures']]
    assert len(failures)==1 and failures[0]['N']==1045 and failures[0]['least_failed_product']==103**3
    assert [(r['N'],r['C'],r['S'],r['q90'],r['strict_tail'],r['equal_at_q'],r['failures'])for r in large]==[
        (33794320,13500470,1350236,104597,1350032,30,0),
        (33794321,13498121,1349280,104297,1349807,24,0),
        (33794322,13499600,1349263,104231,1349952,20,1)]
    assert large[-1]['prime_factors']==[104287,104309,104987]
    part_b='preflight_audit_only/saito_v19_step1_part2.py'
    companion=next((ROOT/'inputs').glob('*Companion*.zip'))
    with ZipFile(companion) as z:
        preflight=z.read(part_b)
        assert preflight.decode().splitlines()[99].strip()=='for N in range(100, 6000):'
    return dict(evidence_class='RETROSPECTIVE_CONTROL',W2_direct_positive_range=[1,1045],
                W2_undefined=[r['N']for r in small if not r['C']],
                W2_crossings_before_322=early,W2_first_crossing_in_companion_scan=322,
                W2_companion_scan_domain=[100,5999],W2_companion_source=part_b,W2_companion_line=100,
                W2_companion_source_sha256=sha256(preflight).hexdigest(),
                W2_first_strict_failure=failures[0],W210_third_controls=large,
                native_all_rows_sha256=sha256(raw).hexdigest())


def run():
    seal=check()
    raw=gzip.decompress((ROOT/'post/history/v17_dense.csv.gz').read_bytes())
    h=sha256(raw).hexdigest()
    archive=next((ROOT/'inputs').glob('Saito_v18_*_Research.zip'))
    with ZipFile(archive) as z:
        manifest=next(k for k in z.namelist() if k.endswith('/intake/PARENT_SHA256SUMS.txt'))
        assert h+'  wheel_w4/dense.csv' in z.read(manifest).decode().splitlines()
    begin=[physical(n)for n in range(1,32)]
    assert all(r['C']==0 or r['q90_cube_minus_U']>0 for r in begin)
    prev=31
    first=first_failure=0
    focus={}
    for row in csv.DictReader(io.StringIO(raw.decode())):
        if int(row['W'])!=6:continue
        n=int(row['N']);q=int(row['q90']);C=int(row['composites'])
        assert n==prev+1 and C>0
        prev=n
        if not first and q**3<=n*n+2*n:
            first=n
        if not first_failure and int(row['strict_bad'])>0:
            first_failure=n
        if n in (first,first_failure) or n==98377:
            focus[n]=row
    assert prev==150000 and first==98378 and first_failure==112707
    anchors=[physical(n)for n in (first-1,first,first_failure)]
    for row in anchors:
        archived=focus[row['N']]
        assert [row[k]for k in ('q90','C','tail','failures','least')]==[int(archived[k])for k in ('q90','composites','strict_tail','strict_bad','first_bad')]
    return dict(evidence_class='RETROSPECTIVE_CONTROL',seal_sha256=seal,archive_sha256=h,
                archive_source='Saito v17 wheel_w4/dense.csv, authenticated by v18 intake/PARENT_SHA256SUMS.txt',
                dense_range=[32,150000],early_direct_range=[1,31],initial_empty_shells=[r['N'] for r in begin if not r['C']],
                first_cube_crossing=first,first_strict_failure=first_failure,physical_controls=anchors,
                third_receiver=third_factor_receipt())


if __name__=='__main__':
    out=run()
    dest=ROOT/'receipts/w6_crossing.json'
    dest.parent.mkdir(exist_ok=True)
    dest.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print(json.dumps(out,sort_keys=True))

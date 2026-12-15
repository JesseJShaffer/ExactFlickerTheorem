"""Finite replay of the cofactor prefix theorem. The test never assumes a prime table."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os


def direct(N, frozen, pulse):
    # Read by descending p, as opposed to the C++ top-down quotient reconstruction.
    X=N*N
    Y=X+2*N
    powers=0
    heights=[0]*(N+1)
    rises=falls=off=0
    for p in frozen(Y):
        if p>X:
            powers+=1
        if not N<p<=Y//6:
            continue
        d=0
        for j in range(X//p+1,Y//p+1):
            m=bool(pulse(2,j))+bool(pulse(3,j))+bool(pulse(5,j))
            v=int(m==0)-int(m>=2)
            heights[j]+=v
            d+=v
            off+=v>0
        rises+=d>0
        falls+=d<0
    cum=[0]
    for v in heights[1:]:
        cum.append(cum[-1]+v)
    return [N,powers,rises,falls,off,max(cum),cum.index(max(cum)),-min(cum),
            N//(10*(N.bit_length()+1)),cum[-1]]


def measure(frozen, pulse):
    here=Path(__file__).resolve().parent
    work=here/'.work'
    work.mkdir(exist_ok=True)
    fast=here/'cofactor_scan.cpp'
    source=sha256(fast.read_bytes()).hexdigest()
    labels="N primes plus_p minus_p eft_off eft_on first_peak deepest_drop allowance signed".split()
    high=[30030,510510,1000001,33554432,33554433,33571391]
    with TemporaryDirectory(dir=work) as tmp:
        exe=Path(tmp)/'readout'
        env=dict(os.environ,TMPDIR=str(tmp))
        check_output(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3',fast,'-o',exe],env=env)
        raw=check_output([exe,*map(str,range(6,3001)),*map(str,high)],env=env)
    assert source==sha256(fast.read_bytes()).hexdigest()
    records=[list(map(int,row.split())) for row in raw.splitlines()]
    assert [x[0] for x in records]==list(range(6,3001))+high
    samples=[6,7,8,11,18,29,30,31,37,83,100,113,209,210,211,251,389,511]
    for n in samples:
        assert records[n-6]==direct(n,frozen,pulse)
    def result(x):
        n=x[0]
        return dict(zip(labels,x,strict=True),balance_room=(n//5)//(n.bit_length()-1),
                    balanced=x[5]+x[9])
    def stats(start,end):
        rows=[x for x in records if start<=x[0]<=end]
        i=max(rows,key=lambda r:r[5]-r[8])
        return dict(L=start,U=end,rows=len(rows),within=sum(r[5]<=r[8] for r in rows),
                    balanced_within=sum(result(r)['balanced']<=result(r)['balance_room'] for r in rows),
                    matched=sum(r[5]==0 for r in rows),max_overrun=result(i))
    return dict(checked_Dual=len(samples),source_sha256=source,all_sha256=sha256(raw).hexdigest(),
                counts=[stats(6,100),stats(101,1000),stats(1001,3000)],
                illustrative=[result(records[n-6]) for n in (210,799,2310,2456)],
                higher=[result(x) for x in records if x[0] in high],
                domain_start=1<<25,shell_rows=sum(2*x[0] for x in records))

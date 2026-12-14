"""Reproduce the shell-specific native triple-credit thresholds and block bounds."""
import argparse, json, shutil, subprocess, tempfile
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

ROOT=Path(__file__).resolve().parent
S=10**8
SHELLS=(5040,10000,40320,48925,100000,250000,362880,1000000,2000000,4000000,8000000,16000000,64000000,128000000)
def log_table():
    with localcontext() as ctx:
        ctx.prec=48
        return [(int((Decimal(1)+Decimal(i)/1024).ln()*S)-1,
                 int((Decimal(1)+Decimal(i)/1024).ln()*S)+1) for i in range(1025)]
def data():
    compiler=shutil.which('g++') or shutil.which('clang++')
    if not compiler:raise RuntimeError('C++17 compiler required for the segmented shell census')
    points=(51,83,129)+SHELLS
    inputs=[*log_table(),*((n,isqrt(isqrt(isqrt(n**9)))) for n in points)]
    with tempfile.TemporaryDirectory() as folder:
        exe=str(Path(folder)/'census')
        subprocess.run([compiler,'-O3','-std=c++17',str(ROOT/'census.cpp'),'-o',exe],check=True)
        ans=subprocess.check_output([exe],input=''.join(f'{a} {b}\n' for a,b in inputs),text=True)
    rows=iter(ans.splitlines()); result=[]
    for n in points:
        a,lo,hi,triples,size=map(int,next(rows).split())
        assert a==n
        bins=[tuple(map(int,next(rows).split())) for _ in range(size)]
        if n in (51,83,129):check_small(n,lo,hi,triples,bins)
        if n not in SHELLS:continue
        def floor(t):
            return [lo-6*sum(v for k,u,v in bins if k>t),hi-6*sum(u for k,u,v in bins if k>t)]
        def normal(z):
            return [z[0]*10**6//(n*S),-(-z[1]*10**6//(n*S))]
        threshold={}
        for name,(low,up) in [('log2',log_table()[-1]),('one',(S,S))]:
            possible=next((t for t in [0]+[k for k,u,v in bins] if floor(t)[1]>=n*low),None)
            certain=next((t for t in [0]+[k for k,u,v in bins] if floor(t)[0]>=n*up),None)
            threshold[name]=[possible,certain]
        result.append(dict(n=n,B6=normal((lo,hi)),distinct_triples=triples,
            threshold_for_target=threshold,largest_integer_onset=bins[-1][0] if bins else 0,
            normalized_floor={str(t):normal(floor(t)) for t in (0,4,8,16,32,64,128)},
            normalized_credit_16=normal((sum(u for k,u,v in bins if k<=16),sum(v for k,u,v in bins if k<=16)))))
    assert next(rows,None) is None
    # Exact moment of the ordered exponent polytope and the prefactors.
    radius=F(3,4)
    volume=radius**2/4-F(2,9)*radius**3
    omitted=F(1,3)*2*F(3,2)**3*volume
    assert volume==F(3,64) and omitted==F(27,256) and 6*omitted==F(81,128)
    return dict(units='Outward millionths of n. Integer-t thresholds are [earliest possible,earliest certified].',
                block_constants=dict(ordered_volume=str(volume),omitted=str(omitted),floor_loss=str(6*omitted)),
                rows=result)

def check_small(n,lo,hi,total,bins):
    end=n*(n+2); late=isqrt(isqrt(isqrt(n**9))); freq={}; true=Decimal(0)
    with localcontext() as ctx:
        ctx.prec=45
        for j in range(2,end//(late+1)+1):
            for z in range(max(late,n*n//j)+1,end//j+1):
                k=z; p=2; fs=[]
                while p*p<=k:
                    while k%p==0: fs.append(p); k//=p
                    p+=1
                if k>1:fs.append(k)
                if len(fs)==1:
                    true-=Decimal((1-2*int(j%2==0))*(1-3*int(j%3==0)))*Decimal(z).ln()
                if j%6==0 and len(fs)==len(set(fs))==3 and j*fs[0]**4>end:
                    t=(j*fs[0]**4+end-1)//end
                    freq.setdefault(t,[]).append(z)
        assert lo<=true*S<=hi and total==sum(map(len,freq.values()))
        assert set(freq)=={k for k,u,v in bins}
        for k,u,v in bins:assert u<=sum(Decimal(x).ln() for x in freq[k])*S<=v

def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true'); a=p.parse_args()
    obj=data(); path=ROOT/'results.json'
    if a.write:path.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert json.loads(path.read_text())==obj
    print('Triprime credit and integer-t thresholds verified on',len(obj['rows']),'shells.')
if __name__=='__main__':main()

"""Joint pulse Gram, wheel-only envelopes and measured error on original quotient windows."""
import argparse
import itertools
import json
from fractions import Fraction
from math import gcd,isqrt,lcm
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
NODES=(10000,10001,10018,10037,1000000,1000001,1000455)
WHEELS=(6,30,210,2310)
SIGNS=(-2,-1,1,2,1,-1)

def cutoff(n):
    return isqrt(isqrt(isqrt(n**9)))

def clipped(n,j):
    return max(cutoff(n),n*n//j),(n*n+2*n)//j

def count(n,d):
    lo,hi=n
    return max(0,hi//d-lo//d)

def gram(window,p,e,q,f):
    a,b=p**e,q**f
    return (p*q*count(window,lcm(a,b))-p*count(window,lcm(a,b//q))
            -q*count(window,lcm(a//p,b))+count(window,lcm(a//p,b//q)))

def reduced_count(table,W,x):
    return x//W*table[-1]+table[x%W]

def profile(n,truth):
    cut=cutoff(n);L=n*n;U=L+2*n
    J=U//(cut+1)
    out={};primes=(2,3,5,7,11)
    for i,W in enumerate(WHEELS):
        table=[0]
        for x in range(1,W+1):table.append(table[-1]+int(gcd(x,W)==1))
        unit=[[0]*6 for _ in range(2)]
        total=[0,0]
        for j in range(7,J+1):
            low=max(cut,L//j);high=U//j
            if low>=high:continue
            side=int(j>W)
            unit[side][j%6]+=reduced_count(table,W,high)-reduced_count(table,W,low)
            total[side]+=high-low
        split=[]
        for k in range(2):
            u=sum(unit[k]);v=sum(truth[i][k])
            assert u>=v and total[k]>=u
            split.append(dict(addresses=total[k],wheel_clear=unit[k],primes=truth[i][k],
                              large_owner=u-v,residual_over_clear=str(Fraction(u-v,u)) if u else None,
                              residual_over_addresses=str(Fraction(u-v,total[k])) if total[k] else None))
        j=W+1
        window=clipped(n,j)
        t=max(0,reduced_count(table,W,window[1])-reduced_count(table,W,window[0]))
        # The open interval can be empty at the lowest sample scales.
        flo=max(0,window[0]+1).bit_length()-1
        ranks=[(p,e) for p in primes if W%p==0 for e in (1,2,3)]
        G=[[gram(window,p,e,q,f) for q,f in ranks] for p,e in ranks]
        for k,(p,e) in enumerate(ranks):
            assert G[k][k]==p*(p-2)*count(window,p**e)+count(window,p**(e-1))
            for h,(q,f) in enumerate(ranks):
                if q==p and e<f:
                    assert G[k][h]==(p-1)*(p*count(window,p**f)-count(window,p**(f-1)))
        out[W]=dict(split=split,gram_first_unfrozen=dict(j=j,window=window,n_clear=t,
            min_binary_mass=t*flo,pulse_indices=ranks,gram=G))
    return out

def qs(b):
    x=sum(c*w for c,w in zip(b,SIGNS))
    y=sum(c*SIGNS[(k+1)%6] for k,c in enumerate(b))
    return x*x-x*y+y*y

def test():
    for W in WHEELS:
        for n,j in [(37,7),(100,11),(157,13)]:
            win=clipped(n,j)
            for p,q in [(2,2),(2,3),(3,5)]:
                for e,f in [(1,1),(1,2),(2,2),(3,2)]:
                    direct=sum((p*(v%p**e==0)-(v%p**(e-1)==0))*
                               (q*(v%q**f==0)-(v%q**(f-1)==0)) for v in range(win[0]+1,win[1]+1))
                    assert gram(win,p,e,q,f)==direct

def build():
    test()
    cc=shutil.which('g++') or shutil.which('clang++')
    with TemporaryDirectory() as d:
        exe=Path(d)/'truth'
        subprocess.run([cc,'-O3','-std=c++17',str(HERE/'truth.cpp'),'-o',exe],check=True)
        req=''.join(f'{n} {cutoff(n)} {isqrt(n*(n+2))}\n' for n in NODES)
        lines=subprocess.check_output([exe],text=True,input=req).splitlines()
    nodes={}
    for n,line in zip(NODES,lines,strict=True):
        head,*raw=map(int,line.split())
        assert head==n and len(raw)==48
        rows=[[raw[12*i+6*k:12*i+6*k+6] for k in range(2)] for i in range(4)]
        nodes[n]=profile(n,rows)
    comparisons=[]
    for a,n in [(10000,10001),(10000,10018),(10000,10037),(1000000,1000001),(1000000,1000455)]:
        for W in WHEELS:
            A=nodes[a][W]['split'][1];T=nodes[n][W]['split'][1]
            at=A['primes'];t=T['primes'];units=T['wheel_clear']
            actual=qs([v-u for v,u in zip(t,at)])
            corners=[qs([k*u-v for k,u,v in zip(endpoint,units,at)]) for endpoint in itertools.product(range(2),repeat=6)]
            # Intersect the box with the exact supplied scalar sum. A vertex
            # leaves at most one free coordinate. Its value is integral here.
            target_total=sum(t)
            fixed=[]
            for free in range(6):
                others=[k for k in range(6) if k!=free]
                for flags in itertools.product(range(2),repeat=5):
                    v=[0]*6
                    for k,f in zip(others,flags):v[k]=f*units[k]
                    v[free]=target_total-sum(v)
                    if 0<=v[free]<=units[free]:
                        fixed.append(qs([x-y for x,y in zip(v,at)]))
            assert actual<=max(fixed)<=max(corners)
            comparisons.append(dict(a=a,n=n,W=W,j_strictly_above=W,actual_3rho2=4*actual,
                                    box_upper_3rho2=4*max(corners),with_measured_exact_total_upper_3rho2=4*max(fixed)))
    return dict(full_carrier=True,prefix_cap_used=False,normalization='unit counts in q windows; rho^2=(4/3)(x^2-xy+y^2)',
                samples=NODES,panels=nodes,comparisons=comparisons)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    data=json.dumps(build(),separators=(',',':'))+'\n'
    file=HERE/'receipt.json'
    if args.write:file.write_text(data)
    elif data!=file.read_text():raise ValueError('Gram receipt mismatch')
    print('Verified clipped same- and cross-prime Grams, four wheel panels, and exact count-energy envelopes.',flush=True)

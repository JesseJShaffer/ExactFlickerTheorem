"""Ablate the cofactor prime-product cut at identical inputs on three transport targets."""
from bisect import bisect_right
import importlib.util
from math import isqrt
from pathlib import Path
import argparse
import json
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
TRANSPORT=HERE.parent/'transport'
spec=importlib.util.spec_from_file_location('v5_receiver',TRANSPORT/'run.py')
T=importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
NODES=(10000,10018,10037,1000000,1000455)
ARMS=((10000,10018),(10000,10037),(1000000,1000455))
STAGES=('wheel6','next_prime_gap','square_gate','square_deletion','prime_product_gate')

def primes_to(n):
    a=bytearray(b'\x01')*(n+1)
    a[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

def data(n,logtable):
    _,cut,_=T.bounds_for(n);L=n*n;U=L+2*n
    zmax=isqrt(isqrt(U//2))
    # Bertrand twice guarantees the two successors of every head.
    zmin=isqrt(isqrt(cut))
    ps=primes_to(max(4*(zmax+1),isqrt(U//(2*(zmin+1)))))
    # Small composite-cofactor rejection queries use only primes <= z.
    # The two successors can both be nearly 2z and 4z in the generic bound.
    largest=ps[bisect_right(ps,zmax)]*ps[bisect_right(ps,zmax)+1]
    lpf=[0]*(largest+1)
    for p in ps[:bisect_right(ps,zmax)]:
        for b in range(p*p,largest+1,p):
            if not lpf[b]:lpf[b]=p
    def weight(q):
        e=q.bit_length()-1;u=1<<e
        k,r=divmod(1024*q,u);den=k*u
        a0,a1=logtable[1024];v0,v1=logtable[k-1024]
        return [e*a0+v0+(r*T.S//den)*2047//2048,e*a1+v1+T.ceil(r*T.S,den)]

    # Each event contributes once for each repeated-prime source u. Its first
    # exclusion stage partitions the original masking loss exactly.
    loss=[[[[0,0] for _ in range(6)] for _ in range(2)] for _ in STAGES]
    counts=[0]*len(STAGES)
    for j in range(2,U//(cut+1)+1):
        V=U//j;lower=max(cut,L//j)
        if V<=lower:continue
        z=isqrt(isqrt(V));i=bisect_right(ps,z);p,pn=ps[i:i+2]
        seam=p*pn
        upper_source=isqrt(V//(z+1))
        for idx in range(i,bisect_right(ps,upper_source)):
            u=ps[idx];u2=u*u
            for b in range(max(z,lower//u2)+1,min(V//u2,seam-1)+1):
                if b==u or b%2==0 or b%3==0:continue
                if b<pn and b!=p:cat=1
                elif b<p*p and 0<lpf[b]<=z:cat=2
                elif b==p*p:cat=3
                elif p*p<b<seam and 0<lpf[b]<=z:cat=4
                else:continue
                counts[cat]+=1
                c=loss[cat][j>6][j%6]
                l,h=weight(u2*b)
                c[0]+=l;c[1]+=h
    return counts,loss

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    opts=p.parse_args()
    table=T.logtable();lt=[list(map(int,l.split())) for l in table.splitlines()]
    with TemporaryDirectory() as d:
        exe=Path(d)/'owners'
        import shutil
        cc=shutil.which('g++') or shutil.which('clang++')
        if not cc:raise RuntimeError('C++17 compiler required for the matched transport baseline.')
        subprocess.run([cc,'-O3','-std=c++17',str(TRANSPORT/'owners.cpp'),'-o',str(exe)],check=True)
        req=''.join('%d %d %d\n'%T.bounds_for(n) for n in NODES)
        rows=T.decode(subprocess.check_output([exe],input=table+req,text=True).splitlines())
    anchors={r['n']:r['normalized_floor']['16'][0] for r in json.loads((HERE.parent/'anchors'/'results.json').read_text())['rows']}
    boxes={};hist={}
    for n in NODES:
        counts,loss=data(n,lt)
        hist[n]=dict(first_excluded_incidence_counts=dict(zip(STAGES[1:],counts[1:])))
        full=rows[n]
        for k,stage in enumerate(STAGES):
            v=[];eq=[]
            for side,s in enumerate(full):
                h=[];eh=[]
                for index,col in enumerate(s):
                    # Subtract the same directed tick weights used by baseline;
                    # interval widths cancel separately because lost events are
                    # an exact subset and use the identical logarithm routine.
                    removed=loss[:k+1]
                    tmp=list(col)
                    tmp[5]=[col[5][ep]-sum(r[side][index][ep] for r in removed) for ep in (0,1)]
                    assert 0<=tmp[5][0]<=tmp[5][1] and tmp[5][1]>=col[3][0]
                    if k>=2:assert tmp[5]==col[3], 'Independent ordinary-square cofactor sieve must recover exact Q'

                    h.append(T.cell(tmp,'wheel6'))
                    if stage=='square_gate':
                        tmp[3]=tmp[5]
                        eh.append(T.cell(tmp,'exact_square'))
                v.append(h);eq.append(eh)
            if stage=='square_gate':boxes[n,'exact_from_b']=eq+[[T.scale(3,c[7]) for c in full[1]]]
            boxes[n,stage]=v+[[T.scale(3,c[7]) for c in full[1]]]
    arm_data=[]
    for a,n in ARMS:
        vals={s:T.compare(boxes[a,s],boxes[n,s],anchors[a],n,a) for s in STAGES}
        def exact(n):
            rec=rows[n]
            return [[T.cell(c,'exact_square') for c in h] for h in rec]+[[T.scale(3,c[7]) for c in rec[1]]]
        vals['exact_debit_both_sides']=T.compare(boxes[a,'exact_from_b'],boxes[n,'exact_from_b'],anchors[a],n,a)
        assert vals['exact_debit_both_sides']==T.compare(exact(a),exact(n),anchors[a],n,a)
        nondec=[vals[s]['floor'] for s in STAGES]
        assert nondec==sorted(nondec)
        arm_data.append(dict(source=a,target=n,stages=vals))
    txt=json.dumps(dict(scale='outward millionths of target n',physical=hist,comparisons=arm_data),indent=2)+'\n'
    path=HERE/'seam_receipt.json'
    if opts.write:path.write_text(txt)
    elif path.read_text()!=txt:raise ValueError('Prime-product seam ablation differs')
    print('Verified three matched transport ablations against exact reciprocal square-product endpoints.')

if __name__=='__main__':main()

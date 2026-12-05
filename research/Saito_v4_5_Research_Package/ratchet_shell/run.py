"""Wave-0 controlled support, exact translated covariance, and an anchored shell ladder."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import isqrt
import argparse,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'tower'))
from incidence import TICK,PREC,ceil,eighth,logint,points,primes_to
import importlib.util
spec=importlib.util.spec_from_file_location('tower_receivers',str(HERE.parent/'tower'/'run.py'))
tower=importlib.util.module_from_spec(spec);spec.loader.exec_module(tower)
WINDOWS=(6,30,210)
SAMPLES=tower.POINTS

def bins(N):
    L,U=N*N,N*N+2*N
    rows=defaultdict(lambda:[[0,0] for _ in range(5)])
    for j,n,m,fs in points(N):
        val=rows[j]
        if len(fs)==1:
            val[0][0]+=1; val[0][1]+=U-m
            continue
        if len(fs)!=3: continue
        hits=sorted({p for p in fs if p*p<=n})
        if len(hits)==2:
            val[4][0]+=1; val[4][1]+=U-m
        for a,b in combinations(hits,2):
            v=a*b
            for k,include in ((1,v>N),(2,v>2*N),(3,N<=2*v<=4*N)):
                if include:
                    val[k][0]+=1;val[k][1]+=U-m
    # Feature numbers: 0=raw prime mass, 1=broad pair, 2=far pair,
    # 3=near pair overlay, 4=length, 5..7=exact v3 quantized pair mass.
    R=[[[[0,0] for _ in range(210)] for _ in range(4)] for _ in range(9)]
    lu=logint(U); cutoff=eighth(N**9*TICK**8)
    for j in range(2,U*TICK//cutoff+1):
        group=sum(j>t for t in WINDOWS)
        r=j%210
        z=R[4][group][r]
        z[0]+=max(0,U*TICK//j-max(ceil(L*TICK,j),cutoff+1))
        z[1]+=max(0,ceil(U*TICK,j)-max(L*TICK//j,cutoff))
        if j not in rows: continue
        lj=logint(j)
        quant_v3=(lu[0]-lj[1])*10**10//PREC
        for k,(c,ds) in enumerate(rows[j]):
            if not c: continue
            z=R[8 if k==4 else k][group][r]
            z[0]+=(lu[0]-lj[1])*c*TICK//PREC-ceil(ds*TICK,U)-ceil(c*2*N*N*TICK,U*L)
            z[1]+=ceil((lu[1]-lj[0])*c*TICK,PREC)-ds*TICK//U
            if k in (1,2,3):
                v=quant_v3*c*(TICK//10**10)
                z=R[k+4][group][r];z[0]+=v;z[1]+=v
    return R

def trans(h,ws,W):
    cols=[(sum(x for x,y in h[i::W]), sum(y for x,y in h[i::W])) for i in range(W)]
    return [tower.add(*(tower.scale(ws[(s+i)%W],v) for i,v in enumerate(cols))) for s in range(W)]

def mul(b,c):
    v=[a*x for a in b for x in c]
    return min(v),max(v)

def compare(h,t,den):
    M=len(h)
    a=[tower.add(x,y) for x,y in zip(h,t)]
    sqs=[tower.scale(F(1,M),tower.add(*(tower.square(b) for b in arr))) for arr in (h,t,a)]
    cv=tower.scale(F(1,M),tower.add(*(mul(x,y) for x,y in zip(h,t))))
    defect=tower.add(sqs[2],tower.scale(-1,sqs[0]),tower.scale(-1,sqs[1]),tower.scale(-2,cv))
    assert defect[0]<=0<=defect[1]
    return dict(rms=[tower.rms(arr,den) for arr in (h,t,a)],
        physical=[tower.scaled(arr[0],den) for arr in (h,t,a)],
        extrema_tail=[tower.scaled((min(l for l,u in t),min(u for l,u in t)),den),
                      tower.scaled((max(l for l,u in t),max(u for l,u in t)),den)],
        signed_head_signal_fraction=tower.scaled((min(F(x,y) for x in h[0] for y in a[0]),
            max(F(x,y) for x in h[0] for y in a[0])),1) if a[0][0]*a[0][1]>0 else None,
        head_variance_fraction=tower.scaled((F(sqs[0][0],sqs[2][1]),F(sqs[0][1],sqs[2][0])),1)
          if sqs[2][0]>0 else None,
        twice_covariance=tower.scaled(tower.scale(2,cv),den*den),
        tail_variance_fraction=tower.scaled((F(sqs[1][0],sqs[2][1]),F(sqs[1][1],sqs[2][0])),1)
          if sqs[2][0]>0 else None)

def analyze(N):
    R=bins(N)
    labels=['raw_prime','pairs_v_gt_N','pairs_v_gt_2N','pairs_near','length',
            'v3_quant_broad','v3_quant_far','v3_quant_near','weighted_Q']
    out={}
    for name,(weights,div) in dict(B6=([-tower.modes(6,j) for j in range(6)],1),**tower.legacy()).items():
        W=len(weights); den=div*TICK*N
        mat=[[trans(h,weights,W) for h in record] for record in R]
        mat.append([[tower.add(m0,tower.scale(-1,m1)) for m0,m1 in zip(a,b)] for a,b in zip(mat[0],mat[4])])
        mat.append([[tower.add(x,tower.scale(F(-1,3),y)) for x,y in zip(c,q)] for c,q in zip(mat[-1],mat[8])])
        table={}
        for cutoff in WINDOWS:
            split=WINDOWS.index(cutoff)+1
            def bundle(arr):
                return ([tower.add(*(arr[k][s] for k in range(split))) for s in range(W)],
                        [tower.add(*(arr[k][s] for k in range(split,4))) for s in range(W)])
            table[cutoff]={label:compare(*bundle(nums),den) for label,nums in zip(labels+['centered_prime','Dpair_true_log_negative_jump'],mat) if label not in ('length','weighted_Q')}
        out[name]=table
    return dict(N=N,banks=out)

def go():
    data=[analyze(n) for n in SAMPLES]
    refs=[[232034,13713],[217338,11981],[540227,11769]]
    for vals,(name,period) in zip(refs,[('canonical30',30),('min_jump30',30),('two_group210',210)]):
        d=data[-1]['banks'][name][period]
        assert [d['v3_quant_broad']['rms'][2][0],d['v3_quant_broad']['rms'][1][0]]==vals
    return dict(units='Log masses, phase RMS and extrema per N, twice covariance per N^2, tail/full variance ratio; all brackets outward in millionths. Head, tail, full in this order.',rows=data,
                ladders=__import__('ratchet').all_ladders(tower))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    obj=go()
    raw=json.dumps(obj,separators=(',',':'))+'\n'
    target=HERE/'wave_ratchet.json'
    if opts.write: target.write_text(raw)
    else:
        assert target.read_text()==raw
        print('Wave-zero phase covariances, v3 support crosscheck, and three neighboring-shell ladders verified.')

from shared import *
import ctypes
import subprocess
from fractions import Fraction as F
import numpy as np
from legendre import pin

CHARTS=(210,840,2310,4620,30030,60060)
def solve(r,fn):
    S,z,c=[r[k] for k in ('S','z','c')]
    first=S*S+1
    # Same child as the largest Batch 20 H1 comparator.
    size=1155;offset=first//30*30
    cells=np.zeros((78,2,9),dtype=np.uint64)
    fn(S,z,c,size,cells.ctypes.data)
    flat=cells.sum(axis=1)
    raw=np.column_stack([flat[:,0],flat[:,1:5].sum(axis=1),flat[:,5:].sum(axis=1)])
    assert raw.tolist()==r['frozen_cells']
    answers={}
    for A in CHARTS:
        segments={}
        for i,lanes in enumerate(cells):
            for lane,row in enumerate(lanes):
                if not any(row):continue
                lo=max(first,offset+30*i);hi=min(first+2*(size-1),offset+30*i+29)
                # A is divisible by 30. Each atom of the frozen partition lies in one wave.
                t=lo//A
                assert hi//A==t
                slot=segments.setdefault((t,lane),[0,0,0,0,F(0),F(0),F(0),[0]*4])
                T=int(row[0]);hits=list(map(int,row[1:]));qa=sum(hits[:4]);qb=sum(hits[4:])
                slot[0]+=T;slot[1]+=qa;slot[2]+=qb
                assert all(not v or lane==(j//2%2)^(j%2) for j,v in enumerate(hits))
                for j in range(4):slot[7][j]+=hits[j]+hits[j+4]
                # Positive lane mass of all head-clear rows minus an upper bound
                # on composite mass from first-owner candidate columns, prior to tail decoding.
                slot[4]+=F(T,hi*hi);slot[5]+=F(qa+qb,lo*lo)
                slot[6]+=F(T,lo*lo)
        results=[0,0];pinc=[0,0];mass_bound=[F(0),F(0)];parts=[]
        for (t,lane),(T,qa,qb,_,weight,debit,all_hi,ch) in sorted(segments.items()):
            lower=max(first,t*A);upper=min(first+2*(size-1),(t+1)*A-1)
            h1=pin(T,qa,qb)['lower'];mass=max(F(0),weight-debit)
            meter=math.ceil(mass*lower**2)
            results[lane]+=max(h1,meter);pinc[lane]+=h1;mass_bound[lane]+=mass
            parts.append([t,lane,T,qa,qb,ch,h1,meter,str(mass),str(all_hi)])
        answers[A]=dict(lanes=results,h1=pinc,parts=parts,lower=sum(results))
    assert max(v['lower'] for v in answers.values())<=r['oracle']
    # Pointwise chart DP using compatible two-lane blocks on the same head.
    dp=[0]*79
    for i in range(78):
        for A in CHARTS:
            j=i+1
            while j<78 and (offset+30*j)//A==(offset+30*i)//A:j+=1
            h=cells[i:j].sum(axis=0)
            v=sum(pin(int(row[0]),int(sum(row[1:5])),int(sum(row[5:])))['lower'] for row in h)
            dp[j]=max(dp[j],dp[i]+v)
    floor=max(r['predictive_floor'],dp[-1],*(v['lower'] for v in answers.values()))
    assert floor<=r['oracle']
    return dict(S=S,charts=answers,historical=r['predictive_floor'],floor=floor,dp=dp[-1],
        cutoff=S,first=first,last=first+2*(size-1),phase=grid(first,2310,3),
        classical=r['classical_x_over_log_difference'],audit_shell_primes=r['oracle'])
def run():
    src=HERE/'shell21.cpp';so=HERE/'shell21.so'
    subprocess.run(['g++','-O3','-std=c++17','-shared','-fPIC',str(src),'-o',str(so)],check=True)
    fn=ctypes.CDLL(str(so)).marginal
    fn.argtypes=[ctypes.c_uint64]*4+[ctypes.c_void_p];fn.restype=None
    old=read(B20/'t1.json')
    # Independent count and exact Abel increments on consecutive, clipped integer shells.
    top=513**2
    ps=set(map(int,common20.history.primes(top)))
    acc=[0,0]
    for s in range(1,513):
        for lane,residue in enumerate((1,3)):
            mass=F(0);debit=F(0);cnt=0
            for n in range(s*s,(s+1)**2):
                if n in ps and n%4==residue:mass+=F(1,n*n);cnt+=1
                if n<(s+1)**2-1:debit+=(2*n+1)*mass
            assert ((s+1)**2-1)**2*mass-debit==cnt
            acc[lane]+=cnt
    assert acc==old['telescope_1_to_512']
    return dict(rows=[solve(r,fn) for r in old['rows']],dual_telescope=acc)
if __name__=='__main__':emit('legendre',run())


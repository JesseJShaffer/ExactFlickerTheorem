"""Generate the four forecast commitments from plans and integer arithmetic only."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import json,os
from math import gcd,isqrt
ROOT=Path(__file__).resolve().parent
def exp_floor(x):
    t=s=Fraction(1)
    for n in range(1,2000):
        t=t*x/n;s+=t
        if n+2>x:
            ub=s+t*x/(n+1)/(1-x/(n+2))
            if int(s)==int(ub):return int(s)
    raise ArithmeticError('Taylor precision')
def designs():
    ds=[]
    for delta in (2502,3002,3600,4200):
        maximum=exp_floor(Fraction(delta,20))
        L=delta//2
        if L%2==0:L-=1
        R=delta-L;live=set(range(-L+2,R,2));m=2;r=0;locks=[]
        for p in range(3,1000,2):
            if any(p%j==0 for j in range(3,isqrt(p)+1,2)):continue
            if m*p>=10**75 or m*p*100000001>maximum:break
            counts=[0]*p
            for s in live:counts[s%p]+=1
            h=max((j for j in range(p) if j not in ((-L)%p,R%p)),key=lambda j:(counts[j],-j))
            locks.append([p,h])
            r+=m*((-h-r)*pow(m,-1,p)%p);m*=p
            live={s for s in live if s%p!=h}
        assert len(str(m))>=45 and gcd(r-L,m)==gcd(r+R,m)==1
        ds.append(dict(delta=delta,M=m,r0=r,L=L,R=R,k_first=1,k_last=10**8,max_admissible_k=(maximum+L-r)//m,phase_locks=locks,interior_uncovered_offsets=sorted(live)))
    return ds
def texts():
    out={}
    for i in range(1,5):
        plan=(ROOT/f'w{i}_plan.txt').read_text()
        d=dict(lane=i,evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,plan=plan)
        if i==3:d['corridors']=designs()
        out[f'forecasts/F{i}.json']=(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
    return out
def run():
    data=texts();dest=ROOT/'FORECAST_COMMITMENTS.txt'
    listing=''.join(sha256(x).hexdigest()+'  '+k+'\n' for k,x in data.items())
    for k,x in data.items():
        if (ROOT/k).exists() and (ROOT/k).read_bytes()!=x:raise ValueError(k)
    if dest.exists() and dest.read_text()!=listing:raise ValueError('original forecast mismatch')
    for k,x in data.items():(ROOT/k).parent.mkdir(exist_ok=True);(ROOT/k).write_bytes(x)
    if not dest.exists():dest.write_text(listing)
    return sha256(listing.encode()).hexdigest()
if __name__=='__main__':print(run())

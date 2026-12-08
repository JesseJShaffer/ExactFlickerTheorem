"""Post-first-advance improvement; no unresolved q*u enumeration in the bound.
Source q=N-j, cofactor u=N+1+j+s, x=M+Ns-j(j+1+s).
Use j intervals solving quadratic inequalities and prime residue rank counts.
"""
import fg_engine as g
from advance import geom,head,units,advance
from bisect import bisect_left,bisect_right
from collections import Counter
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def lowerj(y,s):
    if y<=0:return 0
    h=1+s
    z=max(0,(g.iroot(h*h+4*y,2)-h)//2)
    if z*(z+h)<y:z+=1
    assert z*(z+h)>=y and (z==0 or (z-1)*(z-1+h)<y)
    return z

def upperj(y,s):
    if y<0:return -1
    h=1+s
    z=max(0,(g.iroot(h*h+4*y,2)-h)//2)
    assert z*(z+h)<=y<(z+1)*(z+1+h)
    return z

def quadratic_band(a,U,N,qlo,R,bank,W):
    assert N*N<a<=U<(N+1)*(N+1) and qlo>N//2 and qlo>U-a
    H=N-qlo;M=N*(N+1);J=max(0,(U-M+H*(H+1))//qlo)
    ur=units(W);ind={v:i for i,v in enumerate(ur)};caps=Counter();live=Counter(x%W for x in R)
    by={r:[] for r in ur}
    for q in bank[bisect_left(bank,qlo):]:
        if q>N:break
        assert q%W in by;by[q%W].append(q)
    # s>=0 because q<=N, x>N^2 implies u>N and q+u>=2N+1 (AM-GM or q*(2N-q)<=N^2).
    raw=0;wheelcap=0;groups=0;nonempty=0;intervals=[]
    for s in range(J+1):
        jlo=lowerj(M+N*s-U,s);jhi=min(H,upperj(M+N*s-a,s))
        if jlo>jhi:continue
        lo=N-jhi;hi=N-jlo;groups+=1
        count=bisect_right(bank,hi)-bisect_left(bank,lo);raw+=count
        if not count:continue
        per=Counter()
        for r in ur:
            u=(2*N+1+s-r)%W
            if u not in ind:continue
            c=bisect_right(by[r],hi)-bisect_left(by[r],lo)
            if c:per[(r*u)%W]+=c
        k=sum(per.values());wheelcap+=k
        if not k:continue
        nonempty+=1
        # independent residue subgroup capacities. All q in exactly one s since window width<q.
        for r,v in per.items():caps[r]+=v
        if len(intervals)<10:intervals.append([s,jlo,jhi,count,k,dict(per)])
    coupled=sum(min(live[r],caps[r]) for r in ur)
    return {'qlo':qlo,'qhi':N,'max_s':J,'quadratic_groups':groups,'nonempty_groups':nonempty,'unmasked_group_cap':raw,'wheel_group_cap':wheelcap,'residue_cap':dict(caps),'residue_live':dict(live),'coupled_cap':coupled,'live':len(R),'floor':len(R)-coupled,'sample_intervals':intervals,'cut_residues':[r for r in ur if caps[r]>live[r]]}

def main():
    out=[]
    for N in (10000,1000000,100000000):
        a,U,L=geom(N);bank=g.prime_bank(N);H=g.iroot(N*N*N,4);qlo=N-H
        R=head(a,U,qlo-1,bank)
        # all known earlier head sources may be enumerated; later band not opened yet.
        A=quadratic_band(a,U,N,qlo,R,bank,210)
        # Independent advance affine cap using same live carrier and final source band.
        B=advance(a,U,qlo,N,R,bank,30)
        print('high band advance',N,A['live'],A['unmasked_group_cap'],A['wheel_group_cap'],A['coupled_cap'],A['floor'],'affine',B['coupled_cap'],flush=True)
        actual=set();offers=0
        for q in bank[bisect_left(bank,qlo):]:
            if q>N:break
            u=g.ceil_div(a,q);x=q*u
            if u>=q and x<=U and x in R:actual.add(x);offers+=1
        # qlo^3>U: every remaining composite has exactly one proper source.
        assert qlo*qlo*qlo>U and offers==len(actual) and len(actual)<=A['coupled_cap']<=len(R)
        assert len(actual)<=B['coupled_cap']
        out.append({'N':N,'a':a,'L':L,'head_cut':qlo-1,'advance':A,'affine':B,'post_masked_debit':len(actual),'post_prime':len(R)-len(actual)})
        ROOT.joinpath('results','highband.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print('high band actual',N,len(actual),len(R)-len(actual),flush=True)
if __name__=='__main__':main()

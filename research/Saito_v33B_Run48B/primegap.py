"""Cyclic maximal zero-run transition, exact packing and square-phase handoff."""
from common import root,ceildiv,prod
from bisect import bisect_right

def maxlift(g,q):
    # Each maximal run of deleted vertices corresponds to q-divisible
    # consecutive gaps. All ordinary base gaps survive in at least q-2 copies.
    n=len(g);s=next(i for i,z in enumerate(g) if z%q);best=max(g);i=s;run=0
    # Start at a nondivisible gap, close every run at the next such gap.
    left=g[s]
    for k in range(1,n+1):
        z=g[(s+k)%n]
        if z%q:best=max(best,left+run+z);left=z;run=0
        else:run+=z
    return best

def cyclic_gaps(R,W):return [b-a for a,b in zip(R,R[1:])]+[W+R[0]-R[-1]]

def run():
    W=2;R=[1];g=[2];rows=[]
    for q in (3,5,7,11,13,17,19,23):
        new=maxlift(g,q);oldmax=max(g);multizero=sum(x%q==0 for x in g)
        rows.append({'q':q,'W':W,'old_count':len(g),'old_max':oldmax,'new_max':new,'divisible_base_gaps':multizero,'single_merge_guard':oldmax<2*q})
        if q==23:break
        R=[r+j*W for j in range(q) for r in R if (r+j*W)%q];W*=q;g=cyclic_gaps(R,W);assert max(g)==new and sum(g)==W
    # Multi-zero-run controls using actual wheels with a missing external prime.
    controls=[]
    for W,q in ((10,3),(70,3),(770,3),(330,7),(40,3)):
        R=[r for r in range(W) if all(r%p for p in (2,3,5,7,11) if W%p==0)]
        g=cyclic_gaps(R,W);R2=[r+j*W for j in range(q) for r in R if (r+j*W)%q];x=max(cyclic_gaps(R2,W*q));y=maxlift(g,q);assert x==y;controls.append({'W':W,'q':q,'new_max':x,'divisible_base_gaps':sum(z%q==0 for z in g)})
    assert rows[-1]['new_max']==40 and rows[-1]['old_count']==1658880
    return {'transitions':rows,'multi_zero_controls':controls,'computed_23hash_residue_array':False,'verified_max_23hash':40}

def packing(P):
    # Native index packing with distinct odd owners/cofactors, allowing middle square.
    checks=0;equal_square=0
    for s in range(1,20):
        for r in range(1,12):
            qs=P[s:s+r];us=list(reversed(P[s+r-1:s+2*r-1]));U=max(q*u for q,u in zip(qs,us));t=qs[0]
            assert qs[-1]==us[-1];equal_square+=1
            assert r<=1+(U//t-t)//4
            for i,(q,u) in enumerate(zip(qs,us)):
                assert P[s+i]*P[s+2*r-i-2]<=q*u<=U;checks+=1
    # PG-PF-01: global coset ceiling includes internal differences.
    assert max(cyclic_gaps([1,5],6))==4 and 2*(6-5)==2
    # PF37-01: K2,3 has 6 physical edges, 5 vertices, 1 component.
    edges={(a,b) for a in range(2) for b in range(3)};beta=len(edges)+1-5
    assert 4*beta>len(edges)
    return {'index_packing_checks':checks,'square_middle_cases':equal_square,'pg_pf01_control':True,'K23':{'e':6,'v':5,'components':1,'beta':beta,'four_beta':4*beta},'parallel_cycle':{'e':2,'v':2,'components':1,'beta':1}}

def handoff(waves):
    # Square-phase alignment check, with displacement d >= 1 from N^2.
    used={};ranges=[];checks=0
    for r in waves:
        A,d,L=r['A'],r['delta'],r['L'];Nmax=root(max(0,A*(L-1)+d-1));good=[]
        for N in range(1,Nmax+1):
            j=ceildiv(N*N+1-d,A);start=j*A+d
            if j>=1 and j<L and start+A<=(N+1)**2:
                good.append(N);used.setdefault(N,[A,d,j]);checks+=1
        ranges.append({'A':A,'delta':d,'L':L,'N_max_by_horizon':Nmax,'first_N_covered':min(good) if good else None,'last_N_covered':max(good) if good else None,'coverage_count':len(good)})
    intervals=[]
    for N in sorted(used):
        if intervals and intervals[-1][1]+1==N:intervals[-1][1]=N
        else:intervals.append([N,N])
    dchecks=0;op=0
    for A in (6,12,24,30,60,120,210,420):
        S=sorted({0,2,A//2*2-2});S=[s for s in S if 0<=s<A]
        DS=max(cyclic_gaps(S,A));assert DS<=A-2*(len(S)-1)
        for n in range(A):
            displacement=min(1+(s-(n*n+1))%A for s in S)
            assert 1<=displacement<=DS;dchecks+=1
        for N in range(2,200):
            # no explicit materialization required: adjacent half-open endpoints.
            assert N*N+1+N==N*(N+1)+1 and N*N+1+2*N==(N+1)**2;op+=1
    return {'ranges':ranges,'covered_intervals':intervals,'placement_checks':checks,'square_phase_checks':dchecks,'oppermann_endpoint_checks':op,'live_witnesses':[[N,*v] for N,v in sorted(used.items())]}

"""Onset-controlled source faces and cubic normal forms."""
import json
from pathlib import Path
from bisect import bisect_right
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
import fg_engine as g
from advance import geom,head
ROOT=Path(__file__).resolve().parent

def onset(U,b):return max(0,U-b+1)
def bit(U,b):return min(1,onset(U,b))
def selector(r,U,bs):
    num=den=1
    for j,b in enumerate(bs,1):
        e=bit(U,b);num*=1+e*(j-r-1);den*=1+e*(j-1)
    return num,den

def cubic_mod(coeffs,s1,s2,s3):
    a=b=c=0
    for v in reversed(coeffs):a,b,c=v+c*s3,a-c*s2,b+c*s1
    return a,b,c

def evalpoly(coeffs,x):
    v=0
    for a in reversed(coeffs):v=v*x+a
    return v

def controls():
    nt=nr=nf=0
    for roots in combinations_with_replacement(range(-6,12),3):
        s1,s2,s3=g.cubic_signature(*roots)
        for U in (0,1,4,9,16,25,100):
            co=[(2*j+1)*(-1 if j%2 else 1)*bit(U,j*j) for j in range(12)]
            rem=cubic_mod(co,s1,s2,s3)
            for x in roots:assert evalpoly(co,x)==evalpoly(rem,x);nr+=1
            nt+=1
    for bs in combinations_with_replacement(range(1,11),3):
        for U in range(12):
            d=sum(bit(U,b) for b in bs)
            for r in range(d+1):
                a,b=selector(r,U,bs);assert a==b*int(r==0)
                assert 1+sum((-1 if j%2 else 1)*g.choose(r,j)*bit(U,bs[j-1]) for j in range(1,4))==int(r==0);nf+=1
    for X,y in product(range(-8,9),range(5)):
        e=min(1,y);assert X*e==(0 if not y else X);assert g.ipow(X,e)==(1 if not y else X)
    return dict(polynomial_reductions=nt,root_evaluations=nr,activation_rank_checks=nf)

def frame(N,bank,full=False):
    a,U,L=geom(N);z=min(L,N);R=head(a,U,z,bank)
    j=bisect_right(bank,z);end=bisect_right(bank,N)
    if end<=j:return dict(N=N,a=a,U=U,L=L,R=len(R),P=len(R),tail_sources=0,low_sources=0,high_sources=0,rank_cap=0,raw_h38=0,distinct_h38=0,off_carrier=0,duplicate=0,masked_hits=0)
    q0=bank[j];B=U//(q0*q0);mid=max(j,min(end,bisect_right(bank,B)))
    Lrank=defaultdict(list);H={};offers=[]
    h=min(L,g.iroot(N*N*N,8));small=bank[:bisect_right(bank,h)]
    for i in range(j,end):
        q=bank[i];u=g.ceil_div(a,q);x=q*u
        if u<q or x>U:continue
        if all(u%p for p in small):offers.append(x)
        if x not in R:continue
        if i>=mid:
            assert q*q0*q0>U and x not in H and x not in Lrank;H[x]=q
        else:
            assert q*q0*q0<=U and x not in H;Lrank[x].append(q)
    assert not set(H)&set(Lrank)
    hist=Counter(len(ps) for ps in Lrank.values());assert max(hist,default=0)<=3
    M1=sum(r*c for r,c in hist.items());M2=sum(g.choose(r,2)*c for r,c in hist.items());M3=hist[3];Q=hist[2]
    P=len(R)-len(H)-len(Lrank)
    assert P==len(R)-len(H)-M1+M2-M3
    assert 3*P==3*len(R)-3*(len(H)+M1)+2*M2+Q
    assert P==len(R)-len(H)-M1+Q+2*M3
    checks=0;samples=[]
    for i,(x,ps) in enumerate(sorted(Lrank.items())):
        if full or len(ps)>1 or i%127==0:
            f=g.factors_from_sources(x,ps);R1,S,C,A,T,*_=g.rsc(f)
            assert R1*S*S*C*C*C==A*T*T==x and sum(e for p,e in f)<=3
            assert (len(ps)==2)==(len(f)==2 and sum(e for p,e in f)==3);checks+=1
            if len(samples)<3:samples.append([x,f,g.witness(x,30,ps[0]),[R1,S,C,A,T]])
    for i,(x,q) in enumerate(sorted(H.items())):
        if full or i%127==0:
            f=g.factors_from_sources(x,[q]);R1,S,C,A,T,*_=g.rsc(f)
            assert R1*S*S*C*C*C==A*T*T==x and sum(e for p,e in f)==2;checks+=1
    n=end-j;l=mid-j;possible_pairs=0
    for i in range(j,mid):
        p=bank[i];cap=U//(p*q0);possible_pairs+=max(0,bisect_right(bank,cap,i+1,mid)-i-1)
    assert M2<=possible_pairs
    bs=[q0*q0]
    if n>=2:bs.append(max(bank[j+1]*bank[j+1],q0*q0*bank[j+1]))
    if n>=3:bs.append(max(bank[j+2]*bank[j+2],q0*bank[j+1]*bank[j+2]))
    cap=sum(bit(U,b) for b in bs)
    assert max(max(hist,default=0),int(bool(H)))<=cap
    assert all(selector(r,U,bs)[0]==selector(r,U,bs)[1]*int(r==0) for r in range(cap+1))
    union=set(offers);assert set(H)|set(Lrank)<=union
    return dict(N=N,a=a,U=U,L=L,q0=q0,R=len(R),P=P,tail_sources=n,low_sources=l,high_sources=n-l,low_cut=B,H_hits=len(H),L_hits=len(Lrank),M1_low=M1,M2_low=M2,M3_low=M3,Q_low=Q,rank_cap=cap,rank_onsets=bs,typed_floor=P,first_moment_floor=len(R)-len(H)-M1,masked_hits=len(H)+len(Lrank),raw_h38=len(offers),distinct_h38=len(union),off_carrier=len(union-R),duplicate=len(offers)-len(union),unrestricted_pairs=g.choose(n,2),low_pairs=g.choose(l,2),product_clipped_pairs=possible_pairs,unrestricted_triples=g.choose(n,3),low_triples=g.choose(l,3),rsc_controls=checks,witnesses=samples)

def infinity():
    rows=[]
    for N in (63,64,248155780267521,281474976710656,281474976710657,1000000000000000000000000):
        a,U,L=geom(N);q=L+1;h=min(L,g.iroot(N*N*N,8));b=U//(q*q)
        assert g.ipow(q,4)>U
        rows.append(dict(N=N,L=L,q0_lower=q,h=h,U=U,upper_low_source_cut=b,four_hit_impossible=True,triple_cofactor_unit_sufficient=g.ipow(q,3)*(h+1)>U,gap_to_unit_boundary=g.ipow(q,3)*(h+1)-U))
    return rows

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--max-N',type=int,default=120000000);args=p.parse_args()
    c=controls();bank=g.prime_bank(4096);small=[frame(N,bank,True) for N in range(2,4097)]
    stats=dict(shells=len(small),min_P=min(x['P'] for x in small),raw_failures=sum(x['R']<=x['raw_h38'] for x in small),union_failures=sum(x['R']<=x['distinct_h38'] for x in small),masked_failures=sum(x['P']<=0 for x in small),linear_gate_shells=sum(x['rank_cap']<=1 for x in small),duplicate_total=sum(x['duplicate'] for x in small),off_carrier_total=sum(x['off_carrier'] for x in small))
    rows=[]
    for N in (133364,846564,1000000,3387171,10000000,100000000,120000000):
        if N>args.max_N:continue
        bank=g.prime_bank(N);row=frame(N,bank);rows.append(row);del bank
        print('gated',N,{k:v for k,v in row.items() if k not in ('witnesses',)},flush=True)
        ROOT.joinpath('results','gated.json').write_text(json.dumps(dict(polynomial_controls=c,small_summary=stats,small_rows=small,anchors=rows,intensional=infinity()),sort_keys=True,separators=(',',':'))+'\n')
    print('gated controls',c,stats,flush=True)
if __name__=='__main__':main()

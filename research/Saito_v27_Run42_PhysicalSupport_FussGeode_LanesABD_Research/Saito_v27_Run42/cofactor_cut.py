"""Grouped high-source prime-cofactor cut, no unresolved exact hits in cap."""
import json
from pathlib import Path
from collections import Counter
from bisect import bisect_left,bisect_right
import fg_engine as g
from advance import geom,head,units,strip_count
ROOT=Path(__file__).resolve().parent

def count(arr,a,b):return max(0,bisect_right(arr,b)-bisect_left(arr,a))

def build(a,U,R,bank,qlo,qhi,W,min_width):
    rs=units(W);by={r:[] for r in rs};live=Counter(x%W for x in R)
    for p in bank:
        if p%W in by:by[p%W].append(p)
    caps=Counter();simple=0;group_count=0;nonempty=0
    for s in range(qlo,qhi+1,min_width):
        t=min(qhi,s+min_width-1);m=(s+t)//2
        qs=count(bank,s,t)
        if not qs:continue
        group_count+=1
        ul=max(s,g.ceil_div(a,t));uh=U//s
        ucount=count(bank,ul,uh)
        if not ucount:continue
        simple+=min(qs,ucount)
        groups=Counter()
        qcs={r:count(by[r],s,t) for r in rs};ucs={c:count(by[c],ul,uh) for c in rs}
        for r,k in qcs.items():
            if not k:continue
            for c,j in ucs.items():
                if not j:continue
                rslot=(r*c)%W
                if not live[rslot]:continue
                v=min(k,j,strip_count(a,U,s,t,m,W,r,c))
                if v:groups[rslot]+=v
        if groups:
            nonempty+=1
            for r,k in groups.items():caps[r]+=min(k,qs,ucount)
    cap=sum(min(live[r],caps[r]) for r in live)
    return {'q_range':[qlo,qhi],'group_width':min_width,'groups':group_count,'nonempty':nonempty,'uncoupled_cofactor_interval_cap':simple,'residue_sum_cap':sum(caps.values()),'coupled_cap':cap,'live':len(R),'advance_floor':len(R)-cap,'cut_residues':[r for r,k in caps.items() if k>live[r]],'cap_by_residue':dict(caps)}

def main():
    out=[]
    for N in (10000,100000,1000000):
        a,U,L=geom(N);q0=g.next_prime(L);cut=U//(q0*q0);qlo=max(L+1,cut+1)
        if qlo>N:continue
        bank=g.prime_bank(max(N,U//qlo));R=head(a,U,min(N,qlo-1),bank)
        W=30;width=max(16,g.iroot(L,2)//2)
        res=build(a,U,R,bank,qlo,N,W,width)
        actual=set()
        for q in bank[bisect_left(bank,qlo):bisect_right(bank,N)]:
            u=g.ceil_div(a,q);x=q*u
            if u>=q and x<=U and x in R:actual.add(x)
        assert len(actual)<=res['coupled_cap']<=len(R)
        out.append({'N':N,'a':a,'U':U,'L':L,'q0':q0,'cut':cut,'prime_bank_horizon':max(N,U//qlo),'advance':res,'post_high_debit':len(actual),'post_primes':len(R)-len(actual)})
        print(N,res,'actual',len(actual),flush=True)
    ROOT.joinpath('results','cofactor_cut.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()

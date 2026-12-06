"""Physical marked moments on open-square chains and exact signed wing charges."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
from geometry import FACES,HEAD,PAPER,SUBSETS,score,supported
from sieves import lower_coefficients,selberg


def shape(k,r,height):
    if k<1 or k>r:return 0
    t=r+1-k
    if height==3:return t*t*(3*r-2*t)
    return t**3*(10*r*r-15*r*t+6*t*t)


def wings_table(R,form):
    if form=='cubic':return [shape(k,R,3) for k in range(1,R+1)],R**3
    if form=='quintic':return [shape(k,R,5) for k in range(1,R+1)],R**5
    assert form=='symanzik'
    return [32*shape(k,R,3)-shape(k,2*R,3) for k in range(1,2*R+1)],24*R**3


class Shell:
    def __init__(self,n,M):
        self.n=n;self.M=M;self.L=n*n
        self.span=(n+M)**2-self.L
        self.seams={(n+i)**2-self.L for i in range(1,M)}
        self.card=2*M*n+M*(M-1)
        assert self.card==self.span-1-len(self.seams)
        # Index the physical coordinate u by u+N. The largest skirt is N.
        self.lo=1-n;self.hi=self.span-1+n
        self.length=self.hi-self.lo+1
        self.start=self.L+self.lo
        self.ranks=[0]*self.length
        for p in HEAD:
            for i in range((-self.start)%p,self.length,p):self.ranks[i]+=1
        self.g={f:[score(c,r) for r in self.ranks] for f,c in FACES.items()}
        self.D=[(j,d) for j,t in enumerate(SUBSETS) for d in t]
        self.active=[]
        for j,d in self.D:
            i=(-self.start)%d
            if i<self.length:self.active.append((j,d,range(i,self.length,d)))

    def geometry(self,R,name):
        wid=self.span-1
        b=[0]*self.length
        if name in ('box','W1'):
            peak=(wid//2)*(wid-wid//2) if name=='W1' else 1
            weights=[]
        else:weights,peak=wings_table(R,name)
        for u in range(1,self.span):
            if u not in self.seams:b[u-self.lo]=u*(wid-u) if name=='W1' else peak
        for k,w in enumerate(weights,1):
            b[1-k-self.lo]=b[wid+k-self.lo]=w
        assert len(b)==self.length and all(b[u-self.lo]==0 for u in self.seams)
        return b,peak

    def charges(self,Q):
        ints,s,_,_=selberg(Q,53)
        H=[0]*self.length
        for d,v in ints.items():
            for i in range((-self.start)%d,self.length,d):H[i]+=v
        square=[v*v for v in H]
        assert all(v>=s*s*int(r==0) for v,r in zip(square,self.ranks))
        return square,s*s

    def cases(self,R,name,Qs,upper,totals):
        w,h=self.geometry(R,name);W=sum(w);assert W>0
        prof={Q:[[0,0,0,0] for _ in SUBSETS] for Q in Qs}
        # Signed error and absolute error for each degree. Start all terms
        # at zero-hit discrepancy, then replace only physically hit terms.
        for Q in Qs:
            for j in range(len(SUBSETS)):
                a,b=totals[Q][j]
                prof[Q][j]=[-W*a,W*a,-W*b,W*b]
        hits={}
        for j,d,indices in self.active:
            v=sum(w[i] for i in indices)
            if d<=max(Qs):hits[d]=v
            if not v:continue
            actual=PAPER*v;mu=W*(PAPER//d)
            delta_abs=abs(actual-mu)-mu
            for Q in Qs:
                z=0 if d<=Q else 2
                prof[Q][j][z]+=actual
                prof[Q][j][z+1]+=delta_abs
        wing=[i for i in range(self.length) if not 1<=self.lo+i<self.span and w[i]]
        positive=[i for i in wing if w[i]>0];negative=[i for i in wing if w[i]<0]
        if name=='symanzik':
            assert len(negative)>=2*R
        result={}
        for Q in Qs:
            up,scale=upper[Q]
            charge=sum(w[i]*up[i] for i in positive)
            stats={d:(W*(PAPER//d),abs(d*hits.get(d,0)-W)*(PAPER//d))
                   for d,fs in supported(HEAD,Q)}
            co=lower_coefficients(HEAD,Q,stats)
            main=sum(c*stats[d][0] for d,c in co.items())
            em=sum(abs(c)*stats[d][1] for d,c in co.items())
            gsup=[0]*self.length
            for d,v in co.items():
                for i in range((-self.start)%d,self.length,d):gsup[i]+=v
            assert all(v<=int(r==0) for v,r in zip(gsup,self.ranks))
            assert all(gsup[i]*scale<=up[i] for i in positive)
            subp=sum(-w[i]*gsup[i] for i in negative)
            sg=sum(weight*v for weight,v in zip(w,gsup))
            corrected=F(sg+subp,h)-F(charge,h*scale)
            priced=F(main-em,PAPER*h)+F(subp,h)-F(charge,h*scale)
            assert priced<=corrected
            if name!='W1':
                core=sum(gsup[u-self.lo] for u in range(1,self.span) if u not in self.seams)
                assert corrected==core+F(sum(w[i]*(scale*gsup[i]-up[i]) for i in positive),h*scale)
            supported_case={'source_head_prime':53,'terms':len(co),'max_D':max(co),
                'signed_extended_count_score':str(F(sg,h)),'negative_subsidy':str(F(subp,h)),
                'positive_debit':str(F(charge,h*scale)),'net_signed_count_lower':str(corrected),
                'net_EM_count_lower':str(priced)}
            faces={}
            for f,cc in FACES.items():
                A=cc[0];g=self.g[f]
                signed=sum(x*y for x,y in zip(w,g))
                small_s,small_l,large_s,large_l=[sum((c if k%2==0 else abs(c))*v[k] for c,v in zip(cc,prof[Q])) for k in range(4)]
                canonical=W*sum(c*(a+b) for c,(a,b) in zip(cc,totals[Q]))
                assert signed*PAPER==canonical+small_s+large_s
                assert all(scale*g[i]<=A*up[i] for i in positive)
                # On a negative slot, taking L=g is the maximal valid subsidy.
                # An independent floor is also priced for comparison.
                subsidy=sum(-w[i]*g[i] for i in negative)
                const=min(g)
                safe_floor=sum(-w[i]*const for i in negative)
                corr=F(signed+subsidy,A)-F(charge,scale)
                weaker=F(signed+safe_floor,A)-F(charge,scale)
                core=sum(g[u-self.lo] for u in range(1,self.span) if u not in self.seams)
                assert weaker<=corr
                if name!='W1':
                    rhs=sum(w[i]*(scale*g[i]-A*up[i]) for i in positive)
                    assert corr==F(core*h,A)+F(rhs,A*scale)
                    assert corr<=F(core*h,A)
                norm=W*A*PAPER
                fmt=lambda a:str(F(a,norm))
                faces[f]={'signed_error_L':fmt(small_s),'L1_L':fmt(small_l),
                    'signed_error_H':fmt(large_s),'L1_H':fmt(large_l),
                    'main_minus_L1':fmt(canonical-small_l-large_l),
                    'extended_count_lower':str(F(signed,A*h)) if not negative else None,
                    'signed_extended_score_over_peak':str(F(signed,A*h)),
                    'signed_subsidy_over_peak':str(F(subsidy,A*h)),
                    'constant_floor_subsidy_over_peak':str(F(safe_floor,A*h)),
                    'debit_over_peak':str(F(charge,scale*h)),
                    'deducted_count_lower':str(corr/h),
                    'deducted_main_minus_L1_count_lower':str(F(canonical-small_l-large_l,A*h*PAPER)+F(subsidy,A*h)-F(charge,scale*h)),
                    'deducted_with_constant_floor':str(weaker/h)}
            result[Q]={'faces':faces,'strict_Q_subtree':supported_case,'positive_slots':len(positive),'negative_slots':len(negative),
                       'core_cardinality':self.card,'total_weight':W,'peak':h}
        return result


def produce():
    rows=[]
    for n in (128,256,512,1024,2048):
        for M in (1,2,4,8):
            shell=Shell(n,M);Qs=tuple(sorted({2*n,2*n*M}))
            upper={Q:shell.charges(Q) for Q in Qs}
            totals={Q:[(sum(PAPER//d for d in t if d<=Q),sum(PAPER//d for d in t if d>Q)) for t in SUBSETS] for Q in Qs}
            for R in (n//8,n//4,n//2):
                for name in ('box','W1','cubic','quintic','symanzik'):
                    if name in ('box','W1') and R!=n//8:continue
                    cases=shell.cases(R,name,Qs,upper,totals)
                    for Q,vals in cases.items():
                        rows.append({'N':n,'M':M,'R':0 if name in ('box','W1') else R,
                            'geometry':name,'Q':Q,**vals})
    return {'evidence_class':'CERTIFIED_FINITE','head':list(HEAD),'rows':rows}


if __name__=='__main__':
    Path(__file__).with_name('w2b.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')

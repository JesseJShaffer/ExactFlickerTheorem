"""Continuous one-parameter searches with positive-prefix lower and upper slope controls."""
from pathlib import Path
import sys,json,math
from fractions import Fraction as F
from functools import lru_cache
from mpmath import iv
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'prefix_horizon'))
from hybrid import cap, failure_witness
from arch import number,span,box,exact_end,arch_poles,verify_special,verify_constant
from bank import load
from functools import partial

ROOT=Path(__file__).resolve().parents[1]
DS=(163,427,643,1007,1307,1451,1723,10007,20011)
CS=(F(1,8),F(1,4),F(1,2),F(1),F(2))
H=F(1,2);U6=10**6
def ceil(q,n):return -((-q.numerator*n)//q.denominator)
def floor(q,n):return q.numerator*n//q.denominator
def bounds(x):return [exact_end(x,i) for i in (0,1)]
def rz(x):return F(str(x))
def pos_weight(a,z,k,n):
    q=a*a-z*z
    return n*(a/q if k==1 else 2*a**3/q**2)
def serialize(x):return json.dumps(x,sort_keys=True,separators=(',',':'))+'\n'
@lru_cache(maxsize=30000)
def hybrid_at(s):
    a=s-H
    if a*a>=H:return None
    return cap(a,40)[0]
@lru_cache(maxsize=20000)
def hybrid_box(l,r):
    m=(l+r)/2-H
    if m*m>=H:return F(1)
    lamhi=cap(m,32)[1]
    v=failure_witness(m,lamhi)
    a,b=l-H,r-H;c1=a*a-F(1,4);c2=b*b-F(1,4)
    # At x=1/2 and t^2=v, every admissible lambda satisfies this inequality.
    u2=c2+v;gap=v-u2*u2
    if gap<=0:return F(1)
    top=u2*(u2*u2+v)
    lam=top/(2*a*a*gap)
    return lam/(1+lam)

class Context:
    def __init__(self,D,h):
        self.D=D;self.h=h;self.P=load(D,h)
        self.x=D**h  # log(X) <= h*log(D)/2
        self.logD=iv.ln(D);self.logX=self.logD*h/2
        self.sums_memo={};self.rhs_memo={}
    def sums(self,s):
        if s not in self.sums_memo:self.sums_memo[s]=self.P.sums(number(s))
        return self.sums_memo[s]
    def rhs(self,s):
        if s not in self.rhs_memo:
            u,v=arch_poles(self.D,s);p,q=self.sums(s);a=number(s-H)
            self.rhs_memo[s]=(u-p,v-p-a*q)
        return self.rhs_memo[s]
    def detail(self,s,mix):
        r1,r2=self.rhs(s)
        if mix=='K1':return r1
        if mix=='K2':return r2
        return (r1+number(mix)*r2)/(1+number(mix))
    def target(self,s,b,mix,n):
        a=number(s-H);z=number(b)-number(H)
        if mix=='K1':return pos_weight(a,z,1,n)
        if mix=='K2':return pos_weight(a,z,2,n)
        h=number(mix)
        return (pos_weight(a,z,1,n)+h*pos_weight(a,z,2,n))/(1+h)
    def qbeta(self,s,mix):
        a=number(s-H);R=self.detail(s,mix)
        if R.a<=0:return F(1,2)
        if mix=='K1':z=a*a-2*a/R
        elif mix=='K2':z=a*a-iv.sqrt(4*a**3/R)
        else:
            h=number(mix);w=R*(1+h)
            z=a*a-(a+iv.sqrt(a*a+4*h*a**3*w))/w
        if z.b<=0:return H
        return H+exact_end(iv.sqrt(span(0 if z.a<0 else z.a,z.b)),1)
    def domain(self,fam):
        if fam=='K1':
            l=1+number(F(1,10))/self.logD;r=1+3/self.logD
            return bounds(l)[0],bounds(r)[1]
        return (F(12072,10000) if fam=='K2' else F(1)+F(1,2**18)),F(8)
    def sample(self,fam):
        l,r=self.domain(fam)
        # Stay inside the eta grid even if log D is irrational.
        l=F(ceil(l,U6)+1,U6);r=F(floor(r,U6)-1,U6)
        vals={l,r}
        if fam=='K1':
            vals.update(F(ceil(1+exact_end(number(F(k,10))/self.logD,1),U6),U6) for k in range(2,30))
        else:
            vals.update(F(k,100) for k in (*range(101,151),*range(152,205,2),*range(205,301,5),*range(310,501,10),550,600,700))
            vals.update((F(1207107,10**6),F(120721,10**5),F(1207,1000)))
        return sorted(s for s in vals if l<=s<=r)
    def choices(self,f,s):
        if f=='K1':return ['K1']
        if f=='K2':return ['K2']
        return ['K1','K2'] if (s-H)**2>=H else ['K1',hybrid_at(s)]
    def propose(self,f):
        cand=self.sample(f)
        def rate(s):
            return min((self.qbeta(s,mix),str(mix),mix) for mix in self.choices(f,s))
        # Distinguish a strictly excluded center from a pair threshold equal to 1/2.
        def score(s):
            _,_,mix=rate(s)
            return (max(H,self.qbeta(s,mix)),s,str(mix),mix)
        results=sorted(score(s) for s in cand)
        best=results[0];near=sorted(set(s for _,s,_,_ in results[:4]))
        for s in near:
            idx=cand.index(s);l=cand[max(0,idx-1)];r=cand[min(len(cand)-1,idx+1)]
            for radius in (10,10,10):
                trial=sorted(set(F(round((l+(r-l)*j/radius)*U6),U6) for j in range(radius+1)))
                trial=[u for u in trial if cand[0]<=u<=cand[-1]]
                if not trial:break
                v=min(score(u) for u in trial);best=min(best,v)
                i=trial.index(v[1]);l=trial[max(0,i-1)];r=trial[min(len(trial)-1,i+1)]
            if best[0]==H:break
        return best[1],best[-1]
    def centered_margin(self,f,n):
        base=self.sample(f)
        def score(u):
            return max((exact_end(self.target(u,H,mix,n)-self.detail(u,mix),0),str(mix),mix) for mix in self.choices(f,u))
        s=max(base,key=lambda u:score(u)[0])
        i=base.index(s);l=base[max(0,i-1)];r=base[min(len(base)-1,i+1)]
        for _ in range(3):
            cand=sorted(set([s]+[F(round((l+(r-l)*j/10)*U6),U6) for j in range(11)]))
            cand=[u for u in cand if base[0]<=u<=base[-1]]
            s=max(cand,key=lambda u:score(u)[0]);i=cand.index(s);l=cand[max(0,i-1)];r=cand[min(len(cand)-1,i+1)]
        return s,score(s)[2]
    def prove_no(self,f,b,n=2,depth=21):
        # On [l,r], any function with f'' >= -M is bounded above by
        # max(f(l),f(r))+(r-l)^2 M/8. No unverified point is used.
        b=number(b);memo={}
        def margins(s):
            if s not in memo:
                v=self.rhs(s);a=number(s-H);z=b-number(H)
                memo[s]=tuple(pos_weight(a,z,k,n)-v[k-1] for k in (1,2))
            return memo[s]
        def cover(l,r,k):
            a=number(l);d=a-1;v=number(r-H);gap=number(r-l)
            L=margins(l);R=margins(r)
            m1=2/d**3+2/a**3
            upper1=max(L[0].b,R[0].b)+gap**2*m1/8
            if f=='K1':return upper1<0 or split(l,r,k)
            # psi'' >= -2/s^3-1/s². The finite-source curvature of
            # S1+a*S2 is a*S4-S3 >= -log(X)*S2(l).
            m2=6*v*(1/d**4+1/a**4)+2/a**3+1/a**2+self.logX*self.sums(l)[1]
            upper2=max(L[1].b,R[1].b)+gap**2*m2/8
            if f=='K2':return upper2<0 or split(l,r,k)
            if max(upper1,upper2)<0:return True
            if (r-H)**2<H and upper1<0:
                w=number(hybrid_box(l,r))
                if ((1-w)*upper1+w*upper2)<0:return True
            return split(l,r,k)
        def split(l,r,k):
            if k>=depth:return False
            m=(l+r)/2
            return cover(l,m,k+1) and cover(m,r,k+1)
        l,r=self.domain(f)
        if f=='K3':
            # (1,l): every real target weight is at most n/(1-beta)
            # or n*(1/(1-beta)+a/(1-beta)^2) for K2.
            s=number(l);a=s-number(H);g=1-b
            p,q=self.sums(F(1));c=iv.ln(self.D/(4*iv.pi**2))/2
            low1=1/(s-1)+1/s+c-1-p
            low2=low1+number(H)/(s-1)**2-a*2-a*q
            if not (n/g<low1 and n*(1/g+a/g**2)<low2):return False
        if f!='K1':
            # Analytic s >= 8 tail bound documented in OPERATORS.md.
            assert self.D>=163 and b.b<1
        anchors=[l,r]+[F(1)+F(2)**(-j) for j in range(-2,18) if l<F(1)+F(2)**(-j)<r]
        anchors=sorted(set(anchors))
        return all(cover(u,v,0) for u,v in zip(anchors,anchors[1:]))

def witness(c,s,mix,b,n):
    lhs=c.target(s,b,mix,n);rhs=c.detail(s,mix)
    return {'sigma':str(s),'mix':str(mix),'margin_1e12':box(lhs-rhs,10**12),'rhs_1e12':box(rhs,10**12)}
def case(args):
    d,h=args;c=Context(d,h);result={'D':d,'theta2':h,'X':math.isqrt(d**h)}
    for family in ('K1','K2','K3'):
        s,mix=c.propose(family)
        beta=max(H,c.qbeta(s,mix))
        if beta==H:
            strong,kind=c.centered_margin(family,2)
            if exact_end(c.target(strong,H,kind,2)-c.detail(strong,kind),0)>exact_end(c.target(s,H,mix,2)-c.detail(s,mix),0):
                s,mix=strong,kind
        hi=max(500000,ceil(beta,U6)+int(beta>H))
        if hi>=U6:hi=U6
        if hi<U6:
            w=witness(c,s,mix,F(hi,U6),2);assert w['margin_1e12'][0]>0
        else:w=witness(c,s,mix,F(999999,U6),2)
        lo=U6//2
        if hi>500000:
            # Locate a rigorous lower bound on the optimum over the FULL domain.
            for gap in (4,10,20,50,100,500,1000,2500,5000,10000,25000,50000,100000,200000,500000):
                test=max(500000,hi-gap)
                if test==500000:break
                if c.prove_no(family,F(test,U6)):
                    lo=test;break
        z,mix0=c.centered_margin(family,1);central=witness(c,z,mix0,H,1)
        passed=central['margin_1e12'][0]>0
        unresolved=False if passed else not c.prove_no(family,H,1)
        result[family]=dict(pair_beta_1e6=[lo,hi],pair=w,central=central,central_test=('excluded' if passed else 'no_witness_found' if unresolved else 'infeasible_on_continuous_domain'))
    # Direct certificate for each benchmark target, and for the entire smaller-prefix grid by monotonicity.
    out={}
    for v in CS:
        beta=1-number(v)/c.logD
        low,high=bounds(beta);lo,hi=result['K1']['pair_beta_1e6']
        if F(hi,U6)<=low:
            s=F(result['K1']['pair']['sigma']);m=witness(c,s,'K1',beta,2)
            assert m['margin_1e12'][0]>0
            out[str(v)]=dict(status='excluded',**m)
        elif F(lo,U6)>=high or c.prove_no('K1',beta):
            out[str(v)]={'status':'infeasible_on_continuous_eta'}
        else:
            # If a tolerance bracket straddles a target, search at the target directly.
            cand=c.sample('K1')+[F(result['K1']['pair']['sigma'])]
            s=max(cand,key=lambda u:exact_end(c.target(u,beta,'K1',2)-c.detail(u,'K1'),0))
            m=witness(c,s,'K1',beta,2)
            out[str(v)]=dict(status='excluded' if m['margin_1e12'][0]>0 else 'unresolved',**m)
    result['K1_targets']=out
    s=F(5,4)
    weight=c.detail(s,'K2'); a=number(s-H)
    result['horizon_at_sigma_5_4']=dict(rhs2_1e12=box(weight,10**12),single_minus_rhs_1e12=box(2/a-weight,10**12),
        pair_center_limit_minus_rhs_1e12=box(4/a-weight,10**12),real_edge_minus_rhs_1e12=box(4*a**3/(a*a-number(H)**2)**2-weight,10**12),
        theoretical_edge_sup_minus_rhs_1e12=box(16*iv.sqrt(2)-weight,10**12))
    return result

def main():
    import os
    from concurrent.futures import ProcessPoolExecutor
    tasks=[(d,h) for d in DS for h in range(1,7 if d<10000 else 5)]
    with ProcessPoolExecutor(max_workers=int(os.getenv('ERH_OPERATOR_WORKERS','4'))) as pool:
        rs=list(pool.map(case,tasks))
    for d in DS:
        verify_special(F(5,4))
        verify_constant(d)
        for row in (r for r in rs if r['D']==d):
            for fam in ('K1','K2','K3'):
                for kind in ('pair','central'):
                    verify_special(F(row[fam][kind]['sigma']))
    write=ROOT/'pole_engine/operators.json' 
    write.write_text(serialize({'evidence_class':'CERTIFIED_FINITE','rows':rs}))
    grid=[]
    for d in DS:
        hits={}
        for v in CS:
            rows=[p for p in rs if p['D']==d]
            kval=[p['K1_targets'][str(v)]['status'] for p in rows]
            assert 'unresolved' not in kval,kval
            first=next((i for i,z in enumerate(kval) if z=='excluded'),None)
            assert first is None or all(z=='excluded' for z in kval[first:])
            hits[str(v)]=rows[first]['theta2'] if first is not None else None
        grid.append({'D':d,'theta2_min':hits})
    (ROOT/'prefix_horizon/bisection.json').write_text(serialize({'evidence_class':'CERTIFIED_FINITE','rows':grid}))
if __name__=='__main__':main()

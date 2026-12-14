"""Strict-below-X head. Discard bits and ranked addresses drive cube and quartic debits."""
from bisect import bisect_left,bisect_right
from math import isqrt
from pathlib import Path
import json,sys
from bank import extend_by_strikes,DeductionBank
HERE=Path(__file__).resolve().parent

class SavingsBank:
    def __init__(self,X,U):
        if X<2 or U<X or U>=X**4:raise ValueError('Require prime X and X <= U < X^4')
        self.X=X;self.upper=U
        self.old=extend_by_strikes([2],2,X-1) if X>2 else []
        if any(X%p==0 for p in self.old if p*p<=X):raise ValueError('X must be the first retained prime')
        self.start=len(self.old);self.phi_memo={}
        first_end=min(X*X-1,max(X,U//X))
        self.initial=self.kept(X,first_end)
        # At quartic scale only the prime-cofactor column of the rank-two row
        # needs promoted addresses. Deduct original-bank semiprimes to mint them.
        co_top=max(X,U//X)
        self.extended=[]
        if co_top>=X*X:
            hits=set()
            for i,a in enumerate(self.initial):
                if a*a>co_top:break
                for j in range(i,bisect_right(self.initial,co_top//a)):
                    hits.add(a*self.initial[j])
            self.extended=[b for b in self.kept(X*X,co_top) if b not in hits]
        self.full=self.initial+self.extended
        self.primes=self.old+self.full;self.factor_limit=co_top
    def kept(self,lo,hi):
        pts=[];top=max(hi,1)
        # The OLD head is intentionally partial; the allowed raw supply is its
        # surviving set. The prime table is complete for the initial interval.
        if hi<self.X*self.X:
            prime_bank_max=self.X-1
            assert isqrt(top)<=prime_bank_max
        for l in range(lo,hi+1,65536):
            u=min(hi,l+65535);cut=bytearray(u-l+1)
            for p in self.old:
                for m in range(((l+p-1)//p)*p,u+1,p):cut[m-l]=1
            pts.extend(l+j for j,bit in enumerate(cut) if not bit)
        return pts
    def interval(self,L,U):
        if not self.X-1<=L<=U<=self.upper:raise ValueError('Window outside certified carrier')
        cubes=mixed_lpf=mixed_gpf=distinct=pair=squares=raw=0;rows=[]
        for i,a in enumerate(self.full):
            if a*a>U:break
            lo=max(a,L//a+1);hi=U//a
            if lo>hi:continue
            raw+=hi-lo+1
            idx1=bisect_left(self.full,lo);idx2=bisect_right(self.full,hi)
            n2=idx2-idx1;diag=int(lo<=a<=hi)
            pair+=n2;squares+=diag
            n3=0
            if a*a*a<=U:
                for j in range(i,bisect_right(self.initial,isqrt(U//a))):
                    r=self.initial[j];bot=max(r,L//(a*r)+1);top=U//(a*r)
                    k2=bisect_right(self.initial,top);k1=bisect_left(self.initial,bot)
                    cnt=max(0,k2-k1)
                    equal=int(bot<=r<=top);n3+=cnt
                    if a==r:
                        cubes+=equal;mixed_lpf+=cnt-equal
                    else:
                        mixed_gpf+=equal;distinct+=cnt-equal
            rows.append([a,lo,hi,n2,diag,n3])
        rough=DeductionBank.rough_through(self,U)-DeductionBank.rough_through(self,L)
        total=cubes+mixed_lpf+mixed_gpf+distinct
        assert total==sum(r[5] for r in rows)
        return dict(X=self.X,window=[L,U],initial_bank_size=len(self.initial),
                    new_cofactors=len(self.extended),raw_cofactor_slots=raw,
                    discarded_or_composite_cofactor_slots=raw-pair,rough_supply=rough,
                    square=squares,distinct_semiprime=pair-squares,
                    cube=cubes,lower_repeated=mixed_lpf,upper_repeated=mixed_gpf,distinct_triple=distinct,
                    obstruction=pair+total,primes=rough-pair-total,owners=rows)
def check():
    from verify import factors
    examples=[];tested=0
    for x in (2,3,5,7,11,13,17):
        end=x**4-1;b=SavingsBank(x,end);fac=[()]+[factors(i) for i in range(1,end+1)]
        for l,u in ((x*x-1,x**3-1),(x**3-1,x**3),(x**3,end),(x-1,end),(x**3-1,x*x*b.initial[1]-1)):
            if u>end:continue
            r=b.interval(l,u);targets=[f for f in fac[l+1:u+1] if len(f)>1 and f[0]>=x]
            cats=[sum(len(f)==2 and f[0]==f[1] for f in targets),sum(len(f)==2 and f[0]<f[1] for f in targets),
                sum(len(f)==3 and f[0]==f[-1] for f in targets),sum(len(f)==3 and f[0]==f[1]<f[2] for f in targets),
                sum(len(f)==3 and f[0]<f[1]==f[2] for f in targets),sum(len(f)==3 and f[0]<f[1]<f[2] for f in targets)]
            assert cats==[r[k] for k in ('square','distinct_semiprime','cube','lower_repeated','upper_repeated','distinct_triple')]
            assert sum(len(f)==1 for f in fac[l+1:u+1])==r['primes']
            tested+=1
        if x in (7,11,13):
            cube=SavingsBank(x,x**3-1);w=cube.interval(x*x-1,x**3-1);n=x+1
            shell=cube.interval(n*n,n*n+2*n)
            examples.append([x,len(cube.initial),w['obstruction'],n,shell['rough_supply'],shell['obstruction'],shell['primes']])
    assert examples==[[7,12,25,8,5,1,4],[11,26,90,12,5,0,5],[13,34,131,14,5,1,4]]
    return dict(full_carrier=True,prefix_cap_used=False,windows=tested,cubic_fixtures=examples,
                x7_crossing_shell=SavingsBank(7,360).interval(324,360),
                x7_frozen_prime_bank_first_missing_pair=[7,53,371],
                x7_cubic_pronic_endpoint=539)
if __name__=='__main__':
    if len(sys.argv)==4:
        x,l,u=map(int,sys.argv[1:]);print(json.dumps(SavingsBank(x,u).interval(l,u),indent=2))
    else:
        out=check();path=HERE/'strict_counts.json'
        if '--write' in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n')
        else:assert json.loads(path.read_text())==out
        print('Strict-head cube and quartic debits, all multiplicities and HQ numerical fixtures replayed.')

"""Verify exact LP bases for the expressly shared divisor-pattern and quotient receiver."""
import json
from pathlib import Path
from hashlib import sha256
from math import isqrt
from algebra import (F,TICK,ZERO,combine,solve,plus,sub,times,divide,scale,grid,rounded,log_bounds,evaluate,sign,factors,primes_to)
from predict import bank,count_sources
HERE=Path(__file__).resolve().parent

class Problem:
    def __init__(self,n,mode):
        self.n=n;L=n*n;U=L+2*n
        self.ps=ps=primes_to(n)
        self.e=[factors(d,ps)for d in range(1,n+1)]
        self.D=[d for d in range(1,2*n+1)if all(d%(p*p) for p in ps if p*p<=d) and (d<=n or any(d%p==0 for p in ps))]
        self.b=[F(2*n,d) if mode=='canonical' else F(U//d-L//d) for d in self.D]
        self.B={2:F(2*n*2*(n.bit_length()-1))}
        for p in ps:
            h=p;e=0
            while h<=U:e+=U//h-L//h;h*=p
            combine(self.B,{p:1},-F(2*n,p-1) if mode=='canonical' else -e)
        self.cost={};self.rates={};self.price_basis={};classes={}
        c,p,head,src=bank(n);self.raw={};self.fixed={}
        for d in range(2,n+1):
            vec={2:2*(n.bit_length()-1)};combine(vec,self.e[d-1],-1);self.cost[d]=vec
            first=vec[min(vec)];normalized=tuple(sorted((q,F(v,first))for q,v in vec.items()))
            if normalized not in classes:classes[normalized]=(d,first)
            key,prior=classes[normalized];self.rates[d]={key:F(2*n*prior,d*first)}
            self.price_basis[key]=divide((F(1),F(1)),evaluate(self.cost[key]))
            lo=L//d+1;hi=U//d;self.raw[d]=hi-lo+1
            self.fixed[d]=count_sources(lo,hi,c,p,head,src)[2]

    def primitive(self,key):
        return (F(1),F(1)) if key==0 else self.price_basis[key]

    def cost_at(self,pot,d):
        v={}
        for j,e in pot.items():
            if d%j==0:combine(v,e)
        return v

    def smooth_nonnegative(self,pot,rational=False):
        small=[p for p in self.ps if p*p<=2*self.n];big=[p for p in self.ps if p*p>2*self.n]
        entries=[]
        for d,y in pot.items():
            mask=sum(1<<i for i,p in enumerate(small)if d%p==0)
            g=next((p for p in big if d%p==0),0);entries.append((mask,g,y))
        lowest=None
        for s in range(1<<len(small)):
            vals={}
            for mask,p,y in entries:
                if mask&s==mask:combine(vals.setdefault(p,{}),y)
            base=vals.pop(0,{});negative=False
            for z in vals.values():
                if sign(z)<0:combine(base,z);negative=True
            if s==0 and not negative:
                choice={} if len(vals)<len(big) else next(iter(vals.values()))
                for z in vals.values():
                    dif=dict(z);combine(dif,choice,-1)
                    if sign(dif)<0:choice=z
                combine(base,choice)
            if rational:
                v=base.get(0,0);lowest=v if lowest is None else min(lowest,v)
            else:
                assert sign(base)>=0,('bad smooth column',s,base)
        return lowest

    def dual(self,c,rate):
        if not rate:
            y={int(d):{0:F(t,10**9)}for d,t in c['rational_dual_ticks'].items()}
            err=self.smooth_nonnegative(y,True)
            if err<0:combine(y.setdefault(1,{}),{0:1},-err)
            return y
        keys=c['dual_D'];eq=[];rhs=[]
        for tag,z,*extra in c['dual_equations']:
            d=int(z)
            if tag=='y':eq.append({keys.index(d):1});rhs.append({0:F(extra[0],10**9)});continue
            eq.append({j:1 for j,k in enumerate(keys) if d%k==0})
            rhs.append(self.cost[d] if tag=='x' else {})
        y=dict(zip(keys,solve(eq,rhs)))
        self.smooth_nonnegative(y)
        return y

    def verify_basis(self,c,t=None):
        rate=t is None;D=self.D;n=self.n
        y=self.dual(c,rate);upper=set(c['upper'])
        caps=self.rates if rate else {d:{0:F(self.fixed[d] if d<=t else self.raw[d])}for d in self.raw}
        red={};offset={};slope=ZERO;prefix_upper=ZERO
        for d,b in zip(D,self.b):combine(offset,y.get(d,{}),b)
        for d,Z in self.cost.items():
            v=dict(Z);combine(v,self.cost_at(y,d),-1);red[d]=v
            if rate and sign(v)>0:slope=plus(slope,times(evaluate(v),evaluate(caps[d],self.primitive)))
            if not rate:prefix_upper=plus(prefix_upper,scale((0,max(F(0),evaluate(v)[1])),caps[d][0]))
        if rate:
            inp=dict(self.B);combine(inp,offset,-1)
            C=rounded(divide(evaluate(inp),slope))
        else:C=(F(1),F(1))
        basis=[(kind,int(d))for kind,d in c['basis']]
        assert len(set(basis))==len(basis)==len(D)
        for kind,d in basis:
            assert kind in ('s','x','a')
            if kind=='s':assert d>1 and factors(d,self.ps)
            if kind=='x':assert d in caps and d not in upper
        matrix=[{}for _ in D];rhs=[{0:b} if b else {} for b in self.b]
        for j,(kind,d) in enumerate(basis):
            if kind=='a':matrix[d][j]=1;continue
            for i,k in enumerate(D):
                if d%k==0:matrix[i][j]=1
        for i,k in enumerate(D):
            for d in upper:
                if d%k==0:combine(rhs[i],caps[d],-1)
        sol=solve(matrix,rhs);total_log={};resid=[{}for _ in D]
        def val(row):
            base=row.get(0,0)
            q={k:v for k,v in row.items() if k}
            return plus((base,base),times(C,evaluate(q,self.primitive)))
        for (kind,d),z in zip(basis,sol):
            if kind=='a':assert not z;continue
            assert val(z)[0]>=0,(self.n,kind,d,'negative',val(z))
            if kind=='x':
                v=dict(caps[d]);combine(v,z,-1);assert val(v)[0]>=0,('cap',d)
                if rate and z and v:assert not red[d],('free reduced cost',d,red[d])
                if rate and not v and z:assert sign(red[d])>=0
                if rate and not z and v:assert sign(red[d])<=0
                if not rate:combine(total_log,self.cost[d],z.get(0,0))
            elif rate and z:assert not self.cost_at(y,d),('positive smooth not tight',d)
            for i,k in enumerate(D):
                if d%k==0:combine(resid[i],z)
        for d in upper:
            if not rate:combine(total_log,self.cost[d],caps[d][0])
            else:assert sign(red[d])>=0
            for i,k in enumerate(D):
                if d%k==0:combine(resid[i],caps[d])
        assert all(row=={0:b} for row,b in zip(resid,self.b))
        if rate:
            free={d for kind,d in basis if kind=='x'}|upper
            assert all(sign(v)<=0 for d,v in red.items()if d not in free)
            # The expression (B - sum b*y) / sum a_d*(ell_d-y(S(d)))_+
            # together with the verified y is an exact real representation of C*.
            plain=lambda v:{str(k):str(x)for k,x in sorted(v.items())}
            return {'exact_threshold_interval_dyadic66':grid(C),'dual_log_forms':{str(d):plain(v) for d,v in y.items()},
                    'positive_reduced_cost_slices':[d for d,v in red.items()if sign(v)>0],
                    'symbolic_numerator':plain(inp),'lower_and_upper_certificates_agree':True,'basis_size':len(sol)}
        lower=evaluate(total_log);upperlog=plus(evaluate(offset),prefix_upper)
        lo=sub(lower,evaluate(self.B))[0];hi=sub(upperlog,evaluate(self.B))[1]
        assert lo<=hi and (lo>=0 or hi<0),(self.n,t,lo,hi)
        return {'index':t,'max_mixed_log_minus_required_ticks':grid((lo,hi)),'zero_prime_feasible':lo>=0}

def main():
    rows=[]
    for n in (128,256,512):
        for mode in ('canonical','physical'):
            m=Problem(n,mode);doc=json.loads((HERE/f'proposal_{n}_{mode}.txt').read_text())
            certs=doc['cert'];rate=m.verify_basis(certs['rate'])
            points={int(t):m.verify_basis(c,int(t)) for t,c in certs.items() if t!='rate'};h=doc['break']
            assert points[h-1]['zero_prime_feasible'] and not points[h]['zero_prime_feasible']
            B=evaluate(m.B);harm=sum((F(1,d)for d in range(2,n+1)),F(0))
            separate=scale(B,1/(2*n*harm))
            rows.append({'n':n,'track':mode,'evidence_class':'CERTIFIED_FINITE','basis_witness_sha256':sha256((HERE/f'proposal_{n}_{mode}.txt').read_bytes()).hexdigest(),
                         'A_nonempty_law':True,'B_nonempty_law':True,'visible_moments':len(m.D),'required_log_budget_nat_ticks':grid(B),
                         'uncoupled_mass_only_threshold_ticks':grid(separate),'parametric':rate,'first_infeasible_forced_prefix':h,'prefix_tests':points})
            clo,chi=rate['exact_threshold_interval_dyadic66']
            rows[-1]['sweep_C_equals_one_plus_j_over_20']=['collapse' if (20+j)*TICK<20*clo else 'feasible' if (20+j)*TICK>=20*chi else 'unresolved'for j in range(21)]
            print(n,mode,rate['exact_threshold_interval_dyadic66'],h,flush=True)
    data={'evidence_class':'CERTIFIED_FINITE','dyadic_denominator':TICK,'rows':rows}
    (HERE/'prospective.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()

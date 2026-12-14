"""Exact finite CRT allocation, centered tail estimates and simultaneous divisor prices."""
from capacity import F,E,bank,excess,round_up_ratio,sqrt_up,allocate,PRIMES
from pathlib import Path
from math import prod
from functools import lru_cache
import json,tempfile,subprocess,sys
HERE=Path(__file__).resolve().parent
P=(3,5,7,11,13,17,19,23);PER=prod(P);DEN=128*prod(p-2 for p in P)
SCALE=16*prod(F(p*(p-2),(p-1)**2) for p in P)/DEN
DS=(15,21,35,105)
def floor_micro(x):return max(0,-(-x.numerator*10**6//x.denominator)-1)
def ceil_micro(x):return -(-x.numerator*10**6//x.denominator)
def mean_arm(l,u,h):
    w=2*h;l=max(l,2-w*(1-E)/(2*E))
    if u<=l:return F(0)
    def g(t): return w*(1-E)-2*E*(2-t)
    return max(F(0),((1+E)*(u-l)*(g(l)+g(u))/2-2*E*u*g(u))/h)
def pin(h,d):
    l=2-d;u=F(2);w=2*h
    m=max(mean_arm(l,u,h),mean_arm(2+w-u,2-l,h))
    s=min(4*(d+E*(l+u)),4*(d+w+E*(4+w-u-l)))
    return m/d,s/d
def moments():
    sieve=bank(10001);Q=10**35;var=cov=Q
    for p in range(25,10002,2):
        if sieve[p]:
            d=(p-1)**3;e=d*(p-1)
            var=-(-var*(d+1)//d);cov=-(-cov*(e-1)//e)
    return F(var,Q)/(1-F(1,4*10000**2))-1,F(cov,Q)-1
def read():
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'heads'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'heads.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([str(exe)],text=True)
    groups=[]
    for line in raw.splitlines():
        if line.startswith('P'):
            r,edge,*price,eta=map(int,line.split()[1:]);cells=[]
            groups.append((r,edge,price,eta,cells))
        else:cells.append(tuple(map(int,line.split())))
    return groups
def build():
    v,c= moments()
    cases=[(h,t,d) for h in (F(1,2000),F(1,6)) for t in (F(0),F(7,10))
        for d in ([1-2*h,F(1-2*h)/8,F(63,1000)] if h==F(1,2000) and not t else [1-2*h])]
    best={};joint={};zero={};per={};meta={}
    for r,edge,prices,eta,rows in read():
        mass=F(2)+F(edge,2) if r==4 else F(r)
        assert sum(a[2] for a in rows)==PER
        denom=sum(s*n for s,u,n in rows)
        raw_mean=F(denom,PER)*SCALE; o=F(eta,10**8*denom)
        tail=c+(v-c)*o
        nu=sum(F(p,32)*prod(F(1,k-1) for k in P if d%k==0) for p,d in zip(prices,DS))
        poor=sum(F(p,32*d) for p,d in zip(prices,DS))
        assert raw_mean==16*mass*(1-nu) and sum(u*n for s,u,n in rows)==128*PER*mass*(1-poor)
        assert 0<tail<v and o<=1
        for h,t,d in cases:
            m,supply=pin(h,d);tau=t*(1+h)/d
            for alpha in (F(1,100),F(2,100)):
                spill=raw_mean*(sqrt_up(alpha**2+tail)-alpha)/2
                want=mass*(m-supply*nu)-tau*mass*(1-poor)-spill
                if want<=0:continue
                z=SCALE*(1+alpha);y=tau/128
                # Sort by exact common-denominator gain; no rounded sorting.
                w=z.denominator*y.denominator
                gains=sorted(((k*z.numerator*y.denominator-u*y.numerator*z.denominator,n) for k,u,n in rows),reverse=True)
                needed=want*w*PER;filled=0
                for gain,n in gains:
                    assert gain>0
                    if gain*n>=needed:
                        rate=(filled+needed/gain)/PER;break
                    filled+=n;needed-=gain*n
                else:raise ArithmeticError('Insufficient capacity')
                key=f'{r}/{h}/{t}'
                val=(rate,(str(d),list(prices),str(alpha),str(nu),str(spill),edge))
                for store,condition in ((best,True),(joint,all(prices)),(zero,not any(prices))):
                    if condition and (key not in store or rate>store[key][0]):store[key]=val
    def result(store):
        return {k:dict(lower_millionths=floor_micro(vv[0]),width=vv[1][0],prices_over_32=vv[1][1],
                       alpha=vv[1][2],per_arm_type_discount=vv[1][3],total_spill_upper=vv[1][4],endpoint_weight_over_4=vv[1][5]) for k,vv in store.items()}
    # Disjoint type budgets strictly refine the four overlapping prices. New
    # factors have their own reduced-class supplies, applied simultaneously.
    ss=[]
    for h,t,d in cases:
        m,s=pin(h,d);tau=t*(1+h)/d
        for head in ((3,5,7,11),(3,5,7,11,29),(3,5,7,11,31),(3,5,7,11,29,31),(3,5,7,11,13,17),(3,5,7,11,13,29),PRIMES):
            vbest=max((allocate(m,s,tau,tuple(head),True,a),a) for a in (F(0),F(1,100),F(2,100)))
            upper=allocate(m,s,t/d,tuple(head),False)
            ss.append(dict(h=str(h),threshold=str(t),width=str(d),pins=list(head),lower_millionths=floor_micro(vbest[0]),
                  upper_model_millionths=ceil_micro(upper),alpha=str(vbest[1])))
    return dict(full_carrier=True,prefix_cap_used=False,prime_bank_max=10001,max_raster_target=10001,
        tail_variance_upper=str(v),distinct_offset_tail_covariance_upper=str(c),
        mod3_four_arm_residues=[[0,3],[2],[1]],tuple_best=result(best),all_four_prices=result(joint),
        unpriced=result(zero),single=ss)
if __name__=='__main__':
    out=build();f=HERE/'receipt.json'
    if '--write' in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert out==json.loads(f.read_text())
    print('Exact 2/3/4-midpoint allocations, four simultaneous prices and peeled single-target budgets replayed.')

"""Replay the asymptotic single and tuple allocations with integer/rational evidence."""
from pathlib import Path
import json,sys
from shared import F,TAG,HERE,prod,up,local,rootup,pin,E0,compile_run,improve_bank
from single import compute
from audit_small import oracle

def tuples(E):
    lines=iter(compile_run('tuples').splitlines())
    ps=(3,5,7,11,13,17,19,23);per=prod(ps);v,c=local(23)
    sv=F(16900975,1614437941248000)
    assert sv==F(16,128*prod(p-2 for p in ps))*prod(F(p*(p-2),(p-1)**2) for p in ps)
    best={};all_price={};total=0
    for line in lines:
        t=line.split();assert t[0]=='P';r,edge,*price,eta,n=map(int,t[1:])
        assert n==per
        mass=F(r-2)+F(edge,2)
        nu=sum(F(j,32)*prod(F(1,p-1) for p in ps if d%p==0) for d,j in zip((15,21,35,105),price))
        delta=sum(F(j,32*d) for d,j in zip((15,21,35,105),price))
        normal=16*mass*(1-nu)
        eta=F(eta)*sv/(10**6*per*normal)
        assert F(1,r)<=eta<=1
        variance=c+(v-c)*eta
        hist=[]
        for k in range(3):
            row=next(lines).split();assert row[:2]==['H',str(k)]
            vals=list(map(int,row[2:]));z=list(zip(vals[::2],vals[1::2]));assert sum(n for _,n in z)==per
            hist.append(z)
        for h in (F(1,2000),F(1,6)):
            for t in (F(0),F(7,10)):
                alpha=F(2 if t and r<=4 else 1,100);spill=normal*(rootup(alpha**2+variance)-alpha)/2
                group=0 if not t else (1 if h==F(1,2000) else 2)
                ds=[1-2*h]
                if not t and h==F(1,2000):ds+=[F(i,1000) for i in range(42,88,2)]
                for d in ds:
                    m,s=pin(h,d,E);tau=t*(1+h)/d
                    assert 1000*tau>=[0,700,1225][group]
                    want=mass*(m-s*nu)-tau*mass*(1-delta)-spill
                    if want<=0:continue
                    needed=1000*per*want;used=0
                    for gain,mult in reversed(hist[group]):
                        if needed>gain*mult:
                            needed-=gain*mult;used+=mult
                        else:
                            value=(used+needed/gain)/per;break
                    else:raise RuntimeError('insufficient histogram')
                    key=f'{r}/{h}/{t}'
                    out=dict(evidence_class=TAG,r=r,h=str(h),threshold=str(t),edge_weight_over_four=edge,prices_over_32=price,
                            pin=str(d),strict_lower_millionths=up(value)-1,lower_certificate=str(value))
                    for data,pred in ((best,True),(all_price,all(price))):
                        if pred and (key not in data or F(data[key]['lower_certificate'])<value):data[key]=out
        total+=1
    def cov(p,k):
        vals=[F(p,p-1) if not x%p else F(p*(p-2),(p-1)**2) for x in range(p)]
        v=sum(vals[i]*vals[(i+k)%p] for i in range(p))/p-1
        assert v==(F(1,(p-1)**3) if k%p==0 else -F(1,(p-1)**4))
        return str(v)
    cr={str(p):[cov(p,k) for k in range(1,6)] for p in (3,5,7,29,31)}
    return dict(evidence_class=TAG,profiles=total,local_lags_1_to_5=cr,best=best,joint_all_four_prices=all_price)

def main():
    E,b=improve_bank()
    s,u,x=compute(E)
    return dict(evidence_class=TAG,factorial_error=b,single=s,all_prime_benchmark=u,
            sensitivity=x,tuples=tuples(E),model_scope='fixed proportions; inherited two-form capacity and progression cap',
            max_target=20001,prime_bank_max=20001,independent_oracles=oracle())
if __name__=='__main__':
    result=main();dest=HERE/'receipt.json'
    if '--write' in sys.argv:dest.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(dest.read_text())
    print('PASS exact factorial variance, four type horizons, single-target and 2..6-arm rational bounds.')

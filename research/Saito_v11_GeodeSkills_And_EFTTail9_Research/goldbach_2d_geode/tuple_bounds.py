"""Joint consecutive-start lower bounds with spill parameters and longer tuples."""
from hashlib import sha256
from shared import F,TAG,prod,up,local,rootup,pin,first,E,compile_run

def derive(raw=None):
    if raw is None:raw=compile_run('tuples')
    lines=iter(raw.splitlines())
    ps=(3,5,7,11,13,17,19,23);per=prod(ps);v,c=local(23)
    sv=F(16900975,1614437941248000)
    assert sv==F(16,128*prod(p-2 for p in ps))*prod(F(p*(p-2),(p-1)**2) for p in ps)
    best={};all_price={};best_alpha={};total=0;profiles=[]
    for line in lines:
        t=line.split();assert t[0]=='P';r,edge,*price,eta_n,n=map(int,t[1:])
        assert n==per and r in (12,16) and edge in (2,4)
        mass=F(r-2)+F(edge,2)
        nu=sum(F(j,32)*prod(F(1,p-1) for p in ps if d%p==0) for d,j in zip((15,21,35,105),price))
        delta=sum(F(j,32*d) for d,j in zip((15,21,35,105),price))
        normal=16*mass*(1-nu)
        eta=F(eta_n)*sv/(10**6*per*normal)
        assert F(1,r)<=eta<=1
        variance=c+(v-c)*eta
        assert variance>=0
        hist=[]
        for k in range(12):
            row=next(lines).split();assert row[:2]==['H',str(k)]
            vals=list(map(int,row[2:]));z=list(zip(vals[::2],vals[1::2]));assert sum(n for _,n in z)==per
            assert all(gain>0 and count>0 for gain,count in z)
            hist.append(z)
        profiles.append(dict(evidence_class=TAG,r=r,edge_weight_over_four=edge,prices_over_32=price,
            head_mass=str(mass),priced_type_mean=str(nu),priced_unweighted_mean=str(delta),
            eta_numerator=eta_n,eta_upper=str(eta),tail_variance_upper=str(variance),period=per,
            histogram_cells=[len(z) for z in hist]))
        for ai,alpha in enumerate((F(1,400),F(1,200),F(1,100))):
            spill=normal*(rootup(alpha**2+variance)-alpha)/2
            for h in (F(1,2000),F(1,6)):
                for t in (F(0),F(7,10)):
                    ds=[1-2*h,1-h]
                    if not t and h==F(1,2000):ds+=[F(i,1000) for i in range(42,88,2)]
                    for d in ds:
                        if d>1-2*h:
                            m=first(2-d,2,h,E)/d;s=4*(d+E*(4-d))/d
                        else:m,s=pin(h,d,E)
                        tau=t*(1+h)/d
                        group=0 if not t else (1 if h==F(1,2000) else (3 if d>1-2*h else 2))
                        assert 1000*tau>=[0,700,1225,980][group]
                        want=mass*(m-s*nu)-tau*mass*(1-delta)-spill
                        if want<=0:continue
                        needed=1000*per*want;used=0
                        for gain,mult in reversed(hist[4*ai+group]):
                            if needed>gain*mult:
                                needed-=gain*mult;used+=mult
                            else:
                                value=(used+needed/gain)/per;break
                        else:raise RuntimeError('insufficient histogram')
                        key=f'{r}/{h}/{t}'
                        out=dict(evidence_class=TAG,r=r,h=str(h),threshold=str(t),edge_weight_over_four=edge,
                            prices_over_32=price,pin=str(d),spill_parameter=str(alpha),
                            strict_lower_millionths=up(value)-1,lower_certificate=str(value),
                            target_mean_lower=str(want),normalization=str(normal),spill_upper=str(spill),
                            greedy_full_cells=used,greedy_boundary_capacity= gain,
                            greedy_remaining_mass=str(needed),period=per)
                        for data,k,pred in ((best,key,True),(all_price,key,all(price)),(best_alpha,key+'/'+str(alpha),True)):
                            if pred and (k not in data or F(data[k]['lower_certificate'])<value):data[k]=out
        total+=1
    def cov(p,k):
        vals=[F(p,p-1) if not x%p else F(p*(p-2),(p-1)**2) for x in range(p)]
        value=sum(vals[i]*vals[(i+k)%p] for i in range(p))/p-1
        assert value==(F(1,(p-1)**3) if k%p==0 else -F(1,(p-1)**4))
        return str(value)
    cr={str(p):[cov(p,k) for k in range(1,16)] for p in (3,5,7,11,13,29,31)}
    return dict(evidence_class=TAG,profiles=total,profile_receipts=profiles,
        spill_parameters=['1/400','1/200','1/100'],head_primes=list(ps),head_period=per,
        joint_histograms_sha256=sha256(raw.encode()).hexdigest(),local_lags_1_to_15=cr,
        best=best,joint_all_four_prices=all_price,best_by_spill_parameter=best_alpha,
        scope='attained zero-PNT consecutive-start lower bounds under priced joint CRT constraints; finite profile search, no optimality claim',
        rich_definition='at least one member satisfies J_M^2*V_M >= (7/10)*M, where J_M=sum(1/j,j=2..M)')

if __name__=='__main__':
    import json
    print(json.dumps(derive(),sort_keys=True,indent=2))

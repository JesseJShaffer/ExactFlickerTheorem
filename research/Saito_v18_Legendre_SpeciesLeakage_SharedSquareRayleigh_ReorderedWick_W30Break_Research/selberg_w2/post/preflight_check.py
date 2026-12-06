"""Reprice the historical knapsack using both its exact expanded periods and the specified horizon."""
from physical import *
from joint_engine import bank

def cost(x,w,lo,hi,cap):
    lower=upper=0
    for k,dd in enumerate([lo,hi]):
        order=sorted(range(len(cap)),key=lambda z:w[z]*dd[z],reverse=True)
        left=x;value=0
        for j in order:
            take=min(cap[j],left);left-=take;value+=take*w[j]*dd[j]
            if not left:break
        if not k:lower=value
        else:upper=value
    return lower,upper

def run():
    seal();res=[]
    for row in json.loads(Path(__file__).with_name('v17_selectors.json').read_bytes()):
        n,b=row['N'],row['b'];l=n*n;q=2*n;u=l+q;es=row['e'];v=list(map(int,row['v']))
        if n>1024 and b not in (6,30):continue
        al,ah=matrix(n,b,es);bl,bh=bil(v,al),bil(v,ah)
        ds=[d for d in range(2,n+1) if gcd(d,b)==1];amps=[sum(y for e,y in zip(es,v)if d%e==0)**2 for d in ds]
        fees=[(ln(l)[0]-ln(d)[1],ln(l)[1]-ln(d)[0])for d in ds]
        mult=mobwheel(b)
        periods={d*t for d in ds for t,sg in mult}
        cc=lambda d:sum(sg*(u//(d*t)-l//(d*t)) for t,sg in mult)
        avail=cc(1);capital=[cc(d)for d in ds];old=cost(avail,amps,*zip(*fees),capital)
        # Horizon-preserving per-slice caps are independent of the rail IE experiment.
        safe,_=bank(n);legal=cost(avail,amps,*zip(*fees),[safe[d]for d in ds])
        res.append(dict(N=n,base=b,historical_ratio_tick66=[ticks(F(bl,old[1])),-ticks(-F(bh,old[0]))],
            strict_raw_shared_count_cap_ratio_tick66=[ticks(F(bl,legal[1])),-ticks(-F(bh,legal[0]))],
            distinct_expanded_periods_above_2N=sum(x>q for x in periods),maximum_period=max(periods)))
    dump(ROOT/'receipts/selberg_preflight_check.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=res))
if __name__=='__main__':run()

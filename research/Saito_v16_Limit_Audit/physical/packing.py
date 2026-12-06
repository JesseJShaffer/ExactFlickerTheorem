"""Independent single/pair/triple counts and alternative valid union bounds."""
import json,sys
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
from functools import lru_cache
def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def main(root,dest):
    old=json.loads((root/'gears/packing_forecast.json').read_bytes())['rows']
    rows=[];total_models=compared=0;luc_rows=[]
    for rec in old:
        n=rec['N'];L=n*n;Q=2*n;ps=[p for p in range(2,n+1) if isprime(p)]
        for w in sorted({v['W']for v in rec['models']}):
            rough=[gcd(L+i,w)==1 for i in range(1,Q+1)]
            mask=0
            if w in (2,6):
                mask=int.from_bytes(bytes(sum((int(v)<<j) for j,v in enumerate(rough[k:k+8]))for k in range(0,Q,8)),'little')
                a,b=0,1;j=0;by_index=[]
                while (step:=2*(a+3*b))<Q:
                    events=[0,0]
                    for mid in (2*b,4*b):
                        triple=mask & (mask>>mid) & (mask>>step);events[0]+=triple.bit_count()
                        for p in ps:
                            if w%p==0 or mid%p:continue
                            assert step%p
                            # First admissible address divisible by p; then a geometric bit mask.
                            start=(-L-1)%p
                            pmask=(((1<<(p*((Q-1-start)//p+1)))-1)//((1<<p)-1))<<start
                            events[1]+=(triple&pmask).bit_count()
                    by_index.append(events);a,b=b,a+b;j+=1
                baseline=[sum(x[k]for x in by_index[1:]) for k in (0,1)]
                expected=rec['lucas'][str(w)]
                assert baseline==[expected['embedded_triples'],expected['double_hits_escaping']]
                luc_rows.append({'N':n,'W':w,'j_from_one':baseline,'extra_at_j_zero':by_index[0]})
            @lru_cache(None)
            def moment(d):
                return sum(rough[(-L-1)%d::d])
            rail=[int(gcd(i,w)==1) for i in range(w)]
            pre=[0]
            for value in rail*2:pre.append(pre[-1]+value)
            @lru_cache(None)
            def extrema(s):
                x,y=divmod(s,w);parts=[pre[i+y]-pre[i]for i in range(w)]
                return x*sum(rail)+min(parts),x*sum(rail)+max(parts)
            @lru_cache(None)
            def upper(d):return extrema((Q+d-1)//d)[1]
            for model in [d for d in rec['models'] if d['W']==w]:
                horizon=Q if model['native_rail'] else Q//w
                cuts=[None]*6;covered=[0]*6;active=[p for p in ps if w%p]
                whole=Q//w*sum(rail);goals=[whole,extrema(Q)[0]]+[len([v for v in rough if v])]*4
                for ii,q in enumerate(active):
                    tq=moment(q) if q<=horizon else upper(q)
                    parents=[]
                    for p in active[:ii]:
                        if q*p>horizon:break
                        if (v:=moment(q*p)):parents.append((p,v))
                    def overlap(p,u,r,v):
                        prod=p*r*q
                        return moment(prod) if prod<=horizon else min(u,v,upper(prod))
                    prior=0;pair=0
                    for j,(p,c) in enumerate(parents):
                        pair=max(pair,c)
                        pair_gains=[(v+c-overlap(t,v,p,c),overlap(t,v,p,c))for t,v in parents[:j]]
                        prior=max(prior,c,prior+c-sum(z for _,z in pair_gains),max((z for z,_ in pair_gains),default=0))
                    if 'stage_bounds'in model:
                        assert list(model['stage_bounds'][ii])==[q,tq,pair,prior]
                        compared+=1
                    better=prior
                    # Keep only a subset if its pair-intersection penalty swamps its new mass.
                    if w in (2,6) and n in (30030,32768):
                        for order in (parents,list(reversed(parents)),sorted(parents,key=lambda u:(-u[1],-u[0])),sorted(parents,key=lambda u:(u[1],u[0]))):
                            kept=[];value=0
                            for p,c in order:
                                gain=c-sum(overlap(p,c,t,v) for t,v in kept)
                                if gain>0:
                                    value+=gain;kept.append((p,c))
                            better=max(better,value)
                    for j,quantity in enumerate(((Q+2*q-1)//(2*q),upper(q),tq,tq-pair,tq-prior,tq-better)):
                        assert quantity>=0
                        covered[j]+=quantity
                        if cuts[j] is None and covered[j]>=goals[j]:cuts[j]=q
                assert cuts[:5]==model['floors'] and covered[:5]==model['LP_caps_at_N']
                total_models+=1
                if w in (2,6) and n in (30030,32768):
                    rows.append({'N':n,'W':w,'native':model['native_rail'],'ascending_LP_floor':cuts[4],'additional_subset_cuts_floor':cuts[5]})
    dest.write_text(json.dumps(dict(models=total_models,stage_bounds=compared,order_control=rows,lucas=luc_rows),indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))

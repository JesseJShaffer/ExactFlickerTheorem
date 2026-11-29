"""Exact anchor-cost differences and sufficient terminal-width bounds on physical cofactors."""
from collections import Counter
from core18 import *
from t1gen import ANCHORS,support_bounds,chart
NATIVE=['b16_tiles']
def phase(s,A):return (((s*s+1)|1)%A-1)//2
def charts():
    b=old16('t1')['whole_shell_charts'];arch=read(B14/'t1_prospective.json')
    rows=sorted(b+[chart(s,arch) for s in (10000001,99999999,100000000)],key=lambda r:r['S'])
    out=[]
    for r in rows:
        m=r['m'];a=r['anchors'];data={}
        def partition(A):
            z=next(c for c in a if c['A']==A);opt=optimize(z['stages'],m)
            assert opt['optimal']==z['optimal']
            return z['stages'],opt
        for A in ANCHORS:
            stages,opt=partition(A)
            def cost(cuts):
                acc=0;vec=[]
                for v in stages:
                    acc+=v['raw']
                    if v['hi'] in cuts:
                        gap=v['D'];vec.append(min(acc,m)*2*(gap//2)*(gap-gap//2));acc=0
                assert acc==0
                return vec
            ref=partition(210)[1]['cuts'];own=cost(opt['cuts']);frozen=cost(ref)
            assert sum(own)==opt['optimal'] and sum(frozen)>=sum(own)
            data[A]=dict(value=sum(own),phase=phase(r['S'],A),cuts=opt['cuts'],ref_cost=frozen,saving=sum(frozen)-sum(own),
                         stage_gaps=[v['D'] for v in stages])
        for v in data.values():
            diff=[x-y for x,y in zip(v['ref_cost'],data[210]['ref_cost'])]
            assert sum(diff)-v['saving']==v['value']-data[210]['value'];v['delta_by_stage']=diff
        out.append(dict(S=r['S'],m=m,anchors=data,winners=r['minimizers']))
    # At square-shell origins with S a multiple of the common anchor all five chart phases coincide.
    ties=[(10**i//60060)*60060 for i in (8,9,10,11)]
    return out,[[s,[phase(s,A) for A in ANCHORS]] for s in ties]
def strip(s):
    l=s*s+1;u=(s+1)**2-1;c=root(u,3);z=math.isqrt(math.isqrt((c+1)**3-1));B=(c+1)**3-(c-1)*c*c-1
    src=primes(c+10000);p0=int(src[src.searchsorted(z,'right')]);q0=int(src[src.searchsorted(c,'right')])
    bound=u//(p0*q0);W=60060
    def points(f):
        P=primes(max(c+100,u//(f*p0)))
        v=Counter()
        for p in map(int,P[P.searchsorted(z,'right'):P.searchsorted(min(c,u//(f*q0)),'right')]):
            for q in map(int,P[P.searchsorted(c,'right'):P.searchsorted(min(B//p,u//(p*f)),'right')]):
                t=p*q;start=max(f,(l+t-1)//t,(q+p-1)//p)|1
                for k in range(start,u//t+1,2):v[k]+=1
        return v
    while not (v:=points(max(1,bound-W+1))):W*=2
    end=max(v);W=60060
    while True:
        first=(end-W+1)|1;v=points(first);lp=odd_owners(first,(end-first)//2+1,primes(math.isqrt(end)))
        pk=sorted((k for k in v if not lp[(k-first)//2]),reverse=True)
        if len(pk)>=32:break
        W*=2;assert W<end
    records=[]
    def counts(w):
        a=[(k,x) for k,x in v.items() if end-k<w];allw=np.asarray([x for k,x in a],np.int64)
        bad=np.asarray([x for k,x in a if lp[(k-first)//2]],np.int64)
        total,comp=support_bounds(allw),support_bounds(bad)
        return [len(a)-len(bad),max(0,total[3]-comp[4]),total,comp]
    for m in (5,8,16,32):
        true=1+end-pk[m-1];before=counts(true-1);after=counts(true)
        assert before[0]==m-1 and after[0]==m
        proposed=210*((m*math.isqrt(s)+209)//210)
        # An all-scale geometric bound from m disjoint populated blocks:
        # bound every inter-witness gap by a common measurable spacing G.
        gaps=[end-pk[0]+1]+[p-q for p,q in zip(pk[:m-1],pk[1:m])]
        pilot=max(gaps[:min(m,4)])
        records.append(dict(m=m,width=true,before=before,at=after,aligned=210*((true+209)//210),
                   sqrt_estimate=proposed,sqrt_pass=true<=proposed,pilot=pilot,pilot_pass=true<=m*pilot,
                   certified_gap=max(gaps),sum_gaps=sum(gaps),evidence=pk[:m]))
        assert sum(gaps)==true
    return dict(S=s,c=c,z=z,B=B,end=end,records=records)
def run():
    rows,ties=charts();assert all(not any(z[1]) for z in ties)
    strips=[strip(10**i) for i in range(7,12)]+[strip(2*10**11)]
    # Fix the cube-root coefficient on the smallest shell, then hold it out-of-sample.
    for st in strips:
        for row,pilot in zip(st['records'],strips[0]['records']):
            trial=Q(pilot['width']*root(st['S'],3),root(strips[0]['S'],3))
            row['cube_prediction']=210*math.ceil(trial/210)
            row['cube_pass']=row['width']<=row['cube_prediction']
            k=row['evidence'];m=row['m'];lam=Q(m,210*math.ceil(row['sqrt_estimate']/210))
            borders=[st['end']-v for v in k]
            discrepancy=max([Q(0)]+[lam*w-i for i,w in enumerate(borders)])
            row['prefix_discrepancy']=str(discrepancy)
            row['pincer_envelope']=math.floor((m-1+discrepancy)/lam)+1
            assert row['width']<=row['pincer_envelope']
    assert strips[-2]['records'][0]['width']==old('t1')['shells'][-1]['critical']
    return dict(charts=rows,phase_ties=ties,strips=strips)


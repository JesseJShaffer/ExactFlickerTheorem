"""Exact physical-origin proper-subperiod portfolios with shared prime phases."""
from common19 import *
from balls16 import *
from t2gen import factor
from screen18 import character
from collections import defaultdict
from itertools import combinations
def run():
    fields=sorted({200011,1080703,1442491,*[v['D'] for v in upstream('t3')['screen']['records']]})
    fac={d:factor(d) for d in fields}
    eligible=defaultdict(list)
    for d in fields:
        for p,e in fac[d]:
            if e==1 and p>2 and p<d:eligible[p].append(d)
    candidates=[(p,a,b) for p,ds in eligible.items() for a,b in combinations(ds,2)]
    out=[]
    for q in (31,37,41,43,47,53,59,61,67,71):
        start=q*q;top=q**3-3
        ps=primes(math.isqrt(top+2));a=np.arange(start,top+1,2,dtype=np.int64)
        own=odd_owners(start,len(a)+1,ps);l=own[:-1];u=own[1:]
        rough=((l==0)|(l>=q))&((u==0)|(u>=q))
        a=a[rough];win=((l==0)&(u==0))[rough];N=len(a)
        def bits(x):return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
        good=bits(win);masks={}
        def stream(d,p):
            if (d,p) not in masks:
                rest=d//p
                masks[d,p]=[bits((character(-d,a+((j*pow(rest,-1,p))%p)*rest)==-1)&(character(-d,a+2+((j*pow(rest,-1,p))%p)*rest)==-1)) for j in range(p)]
            return masks[d,p]
        records=[]
        for p,dl,du in candidates:
            m=math.lcm(dl//p,du//p);assert dl//math.gcd(m,dl)==du//math.gcd(m,du)==p
            masks0=[l|u for l,u in zip(stream(dl,p),stream(du,p))]
            x=[v.bit_count() for v in masks0];s=sum(x);t=sum(z*z for z in x);V=p*t-s*s
            loss=(masks0[0]&~good).bit_count();disc=(s-p*loss)**2-(p-1)*V
            floor=max(0,-((math.isqrt((p-1)*V)-s)//p))
            assert floor<=min(x) and (floor>loss)==(s>p*loss and disc>0)
            eta=outer(1-iv.ln(pt(Q(V,p*p)))/(2*iv.ln(I(N)))) if V else None
            one=[]
            for ch in (stream(dl,p),stream(du,p)):
                cx=[a.bit_count() for a in ch];ss=sum(cx);vv=p*sum(a*a for a in cx)-ss*ss
                one.append(max(0,-((math.isqrt((p-1)*vv)-ss)//p))-(ch[0]&~good).bit_count())
            relaxed=[(a|b).bit_count() for a in stream(dl,p) for b in stream(du,p)]
            ss=sum(relaxed);h=p*p;vv=h*sum(a*a for a in relaxed)-ss*ss
            rc=max(0,-((math.isqrt((h-1)*vv)-ss)//h))-loss
            records.append(dict(single_channel_floors=one,relaxed_surplus=rc,relaxed_minimum=min(relaxed),pair=[dl,du],p=p,stride=m,s=s,t=t,variance=[V,p*p],loss=loss,discriminant=disc,
                                  minimum=min(x),floor=floor,surplus=floor-loss,eta_c1=eta,physical_wins=(masks0[0]&good).bit_count()))
        shared=next(r for r in records if r['p']==59 and r['pair']==[1080703,1442491])
        best=max(records,key=lambda r:r['surplus']);out.append(dict(q=q,N=N,shared=shared,best=best,records=records))
    for i,z in enumerate(out):
        v=z['shared'];p=v['p'];z['shared_variance_ratio']=str(Q((v['s']-p*v['loss'])**2,(p-1)*v['variance'][0]))
        if i:
            prev=out[i-1];z['shared_secant_eta']=outer(1-iv.ln(pt(Q(v['variance'][0],prev['shared']['variance'][0])))/(2*iv.ln(pt(Q(z['N'],prev['N'])))))
    return dict(library=fields,candidates=len(candidates),rows=out)
if __name__=='__main__':run_mode('t2',run)


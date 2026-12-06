"""Bound beyond-horizon small-prime charge via *donor* valuations only,
using the BUF(1) raw-moment polytope. No beyond-horizon period query."""
from heron_forecast import *
def round_dual(a,b,y,cost):
    yt=[int(Fraction(float(v))*QLOG//1) for v in y]
    violation=0
    for j,t in enumerate(cost):
        v=sum(yt[i] for i in a.indices[a.indptr[j]:a.indptr[j+1]])
        violation=max(violation,v-(t*QLOG//SCALE))
    yt[0]-=violation
    return Fraction(sum(z*int(t) for z,t in zip(yt,b)),QLOG)
def run():
    n,w=32768,6
    a,b,rr,keys,base=matrix(n,w,'BUF',1);Q=2*n;h=rows(n,w)
    ps={p for p in range(2,n+1) if gcd(p,w)==1 and len(divisors(p))==2}
    l,hg=log_interval(n*n);bl=int(b[0])*l;bh=int(b[0])*hg
    for p in ps:
        v=p;l,hg=log_interval(p)
        while v<=Q:
            bl-=h.get(v,0)*hg;bh-=h.get(v,0)*l;v*=p
    low=[0]*len(keys);high=[0]*len(keys)
    for j in range(base,len(keys)):
        s=int(keys[j])
        for i in a.indices[a.indptr[j]:a.indptr[j+1]]:
            p=int(rr[i])
            if p not in ps:continue
            e=p
            while s%e==0:
                if e>Q:
                    l,hg=log_interval(p);low[j]+=l;high[j]+=hg
                e*=p
    bounds=[]
    for c in [low,[-v for v in high]]:
        prop=linprog([v/SCALE for v in c],A_eq=a,b_eq=b,bounds=(0,None),method='highs',options={'time_limit':50,'threads':1})
        assert prop.success
        bounds.append(round_dual(a,b,prop.eqlin.marginals,c))
    lo=Fraction(bl,SCALE)+bounds[1];hi=Fraction(bh,SCALE)-bounds[0]
    print(float(lo),float(hi),flush=True)
    out={'raw_B_interval':[str(lo),str(hi)],'target_label_queries':0,'auxiliary_universe':'BUF1','evidence_class':'rational_dual_lower_upper'}
    (BASE/'refined_raw_budget.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    return lo,hi
if __name__=='__main__':run()

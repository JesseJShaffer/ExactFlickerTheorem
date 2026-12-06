"""Exact nonnegative residual prices on abstract head columns for a given aggregate dual."""
from majorant import *
def process(n,b,payload,source):
    lo,hi,ids,logs,a=payload;s=Support(n);q=s.Q;den,aa,law,M,H=standard(s,b);unit=S*den**2
    rho=int(source['price_unit']);v0=[0]*q
    for d,w in source['deficit_dual_ticks']:v0[d-1]=int(w)
    ar=a.tocsr();rr=[s.row(d) for d in range(1,q+1)]
    cs=[]
    for j,h in enumerate(ids):
        ds=a.indices[a.indptr[j]:a.indptr[j+1]]
        w=sum(aa.get(int(e)+1,0) for e in ds)**2 if gcd(h,b)==1 else 0
        cost=max(0,w*(ln(hi)[0]-logs[j][1]))*rho//unit-sum(v0[int(e)] for e in ds)
        assert cost>=0
        cs.append(cost)
    def adj(d):return ar.indices[ar.indptr[d]:ar.indptr[d+1]]
    pure=[]
    for d in range(q):
        leaf=adj(d)
        if len(leaf):
            c=min(cs[j] for j in leaf)
            if c:pure.append((rr[d]*c,d))
    best=0;result=v0
    orders=[[d for _,d in sorted(pure,reverse=True)],[d for _,d in sorted(pure,key=lambda x:(-int(ar.indptr[x[1]+1]-ar.indptr[x[1]]),-x[0],-x[1]))]]
    for order in orders:
        cc=cs.copy();v=v0.copy();gap=0
        for d in order:
            leaf=adj(d);add=min(cc[j] for j in leaf)
            if not add:continue
            v[d]+=add;gap+=add*rr[d]
            for j in leaf:cc[j]-=add
        if gap>best:best=gap;result=v
    # Full exact independent repricing on every legal head is also performed by grid_replay.
    source=dict(source);source['deficit_dual_ticks']=[[d+1,str(v)] for d,v in enumerate(result) if v];source['proposal']='polished supported Möbius/cover'
    val=(F(M*(ln(s.l)[0]-ln(hi)[1]),unit)+F(sum(r*v for r,v in zip(rr,result)),rho))*den**2/H
    return val,source
if __name__=='__main__':
    for n in (16384,32768):
        a=assemble(n,'buf1')
        for b in (1,2,6,30):
            f=ROOT/'selberg_w2'/'certs'/f'N{n}-b{b}-buf1-mobius.json'
            v,r=process(n,b,a,json.loads(f.read_text()));print(n,b,float(v),flush=True)
            dump(f.with_name(f'N{n}-b{b}-buf1-polished.json'),r)

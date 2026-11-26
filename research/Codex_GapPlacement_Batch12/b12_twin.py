"""Guarded CRT product-ray floors and deterministic twin coalescence caps."""
from b12_common import *
from b12_budget import envelope,exact_stages
from b10_gap import lattice
from b10_t1 import cases
from b10_t3 import omc
POWERS=tuple(range(38,46))
WHEELS=(7,11,13)
def prospective(job,base):
    _,place,X,label,lo,hi=job;alpha=int(label)
    assert (X,place,alpha,lo,hi)==(base['X'],base['place'],base['alpha'],base['lo'],base['hi'])
    z=root(hi,4);ps=conductors(isqrt(hi),'native')
    first,n=lattice(lo,hi,6)
    qs=np.asarray([root(X**j,100) for j in POWERS],np.int64)
    r=np.zeros((len(qs),10),np.int64);f=native('b12_caps').bilateral_floor
    f.argtypes=[i64,i64,U,i64,i64,I,i64,I];f.restype=None
    f(first,n,ps,len(ps),z,qs,len(qs),r)
    fallback=base['partition_frechet'];H=base['H1_alone'];rows=[]
    for beta,Q,values in zip(POWERS,qs.tolist(),r.tolist(),strict=True):
        groups,candidates,ex,*rest=values
        lower=rest[:3]
        assert all(x<=ex for x in lower) and lower==sorted(lower)
        rows.append(dict(beta=beta,Q=Q,crt_groups=groups,raw_candidates=candidates,
            head_exact=ex,wheels=[dict(B=B,credit=x,grouped_raw=g,floor=H+x,fallback_floor=H+max(x,fallback))
                                    for B,x,g in zip(WHEELS,lower,rest[3:6],strict=True)]))
    h=dict(X=X,place=place,alpha=alpha,lo=lo,hi=hi,z=z,H1=H,fallback=fallback,rows=rows)
    if alpha in (60,65):h['budget']=envelope(lo,hi,6,z,ps)
    return h
def build():
    old=verified_prior(B11,'t1b')
    return [prospective(j,b) for j,b in zip((i for i in cases() if i[0]=='T1b'),old,strict=True)]
def audit(rows):
    output=[];prior=prior_audit(B11,'t1b')
    for r,src in zip(rows,prior,strict=True):
        lo,hi,z=r['lo'],r['hi'],r['z'];first,n=lattice(lo,hi,6);x=first+6*np.arange(n,dtype=np.int64)
        lp,gp,raw,truth=owners(first,int(x[-1])+2,'audit')
        a,b=lp[::3],lp[1::3];L=truth[::3].astype(bool);U0=truth[1::3].astype(bool)
        pair=L&U0;cols=omc(n,L.sum(),U0.sum(),pair.sum(),int(np.where(x[pair]%4==1,1,-1).sum()))
        head=((a==0)|(a>z))&((b==0)|(b>z))
        D=~L[head];F=~U0[head];m=len(D)
        J=int((D&F).sum())
        H=m-int(D.sum())-int(F.sum())
        assert cols==src['omc'] and H==r['H1'] and H+J==int(pair.sum())
        cuts=[j*m//32 for j in range(33)]
        lower=sum(max(0,int(D[l:h].sum())+int(F[l:h].sum())-(h-l)) for l,h in zip(cuts,cuts[1:]))
        assert lower==r['fallback']<=J
        for q in r['rows']:
            Q=q['Q'];exact=int((head&(a>z)&(a<=Q)&(b>z)&(b<=Q)).sum())
            assert exact==q['head_exact']
            assert all(w['credit']<=exact and w['fallback_floor']<=int(pair.sum()) for w in q['wheels'])
        rec=dict(omc=cols,head=m,J=J,owner_digests=[sig(memoryview(x0)) for x0 in (lp,gp,raw)],
            arm_owners=[int((a>z).sum()),int((b>z).sum())])
        if 'budget' in r:
            death=np.where(a==0,b,np.where(b==0,a,np.minimum(a,b)))
            ps=conductors(isqrt(hi),'audit');order=np.where(head&(death>0),ps.searchsorted(death)+1,0).astype(np.uint32)
            state=2*head.astype(np.uint8)-pair.astype(np.uint8)
            rec['budget']=exact_stages(state,order,ps,r['budget'])
        output.append(rec)
    return dict(soundness_violations=0,windows=len(rows),paired_slots=sum(v['omc'][0] for v in output),rows=output)


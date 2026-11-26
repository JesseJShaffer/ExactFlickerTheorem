from b13_budget import *
from b10_t1 import cases
from b10_t3 import omc
def build():
    result=[]
    for _,place,X,label,lo,hi in (j for j in cases() if j[0]=='T1b'):
        z=root(hi,4);p=conductors(isqrt(hi),'native');first,n=lattice(lo,hi,6)
        beta=range(35,43);qs=np.array([root(X**b,100) for b in beta],np.int64)
        val=np.zeros((len(qs),7),np.int64);total=np.zeros(3,np.int64)
        f=native('b13_credit').credits;f.argtypes=[i64,i64,U,i64,i64,I,i64,I,I];f.restype=None
        f(first,n,p,len(p),z,qs,len(qs),val,total)
        head,H,fallback=total.tolist()
        credit=[]
        for b,Q,(ng,raw,*floors) in zip(beta,qs.tolist(),val.tolist(),strict=True):
            assert floors==sorted(floors)
            credit.append(dict(beta=b,Q=Q,groups=ng,raw=raw,wheels=[
                dict(B=w,J_small=j,floor=H+j,fallback_floor=H+max(fallback,j))
                for w,j in zip((7,11,13,17,19),floors,strict=True)]))
        r=dict(X=X,alpha=int(label),place=place,lo=lo,hi=hi,z=z,m=head,H1=H,frechet32=fallback,credits=credit)
        if int(label) in (60,65):
            r['budget']=sweep(lo,hi,6,z,p,[40,42,44,46,48],hi)
            assert r['budget']['m']==head
        result.append(r)
    return result
def audit(rows):
    from b12_budget import exact_stages,gap_gain
    out=[]
    for r in rows:
        first,n=lattice(r['lo'],r['hi'],6);z=r['z'];x=first+6*np.arange(n,dtype=np.int64)
        l,g,raw,prime=owners(first,int(x[-1])+2,'audit')
        a,b=l[::3],l[1::3];L=prime[::3].astype(bool);R=prime[1::3].astype(bool)
        head=((a==0)|(a>z))&((b==0)|(b>z));pair=L&R
        H=int(head.sum())-int((head&~L).sum())-int((head&~R).sum())
        J=int((head&~L&~R).sum());m=int(head.sum())
        assert H==r['H1'] and m==r['m'] and H+J==int(pair.sum())
        cuts=[k*m//32 for k in range(33)];D=(~L)[head];F=(~R)[head]
        assert sum(max(0,int(D[i:j].sum()+F[i:j].sum())-j+i) for i,j in zip(cuts,cuts[1:]))==r['frechet32']<=J
        balances=[]
        for q in r['credits']:
            exact=int((head&(a>0)&(b>0)&(a<=q['Q'])&(b<=q['Q'])).sum())
            assert all(v['J_small']<=exact<=J and v['fallback_floor']<=int(pair.sum()) for v in q['wheels'])
            balances.append(dict(beta=q['beta'],exact_selected=exact,J_minus_credit=[J-w['J_small'] for w in q['wheels']]))
        item=dict(X=r['X'],alpha=r['alpha'],place=r['place'],J_both=J,balances=balances,
                  omc=omc(n,L.sum(),R.sum(),pair.sum(),int(np.where(x[pair]%4==1,1,-1).sum())),
                  LPF_GPF_raw_sha256=[sig(memoryview(a)) for a in (l,g,raw)])
        if 'budget' in r:
            budget=r['budget'];p=conductors(isqrt(r['hi']),'audit')
            death=np.where(a==0,b,np.where(b==0,a,np.minimum(a,b)))
            order=np.where(head&(death>0),p.searchsorted(death)+1,0).astype(np.uint32)
            state=2*head.astype(np.uint8)-pair.astype(np.uint8)
            first_variant=budget['variants'][0]
            adapter=dict(head=m,bands=[dict(lo=s['lo'],hi=s['hi'],raw=s['raw'],C_raw=gap_gain(s['D']),C_grouped=gap_gain(s['D'])) for s in first_variant['stages']])
            obs=exact_stages(state,order,p,adapter)
            for v in budget['variants']:
                assert obs['gain']<=v['optimal']
                assert all(t['exact_C']<=gap_gain(s['D']) and t['kill']<=s['raw'] for s,t in zip(v['stages'],obs['stages'],strict=True))
            item['stages']=obs
        out.append(item)
    return dict(soundness_violations=0,windows=len(out),rows=out)

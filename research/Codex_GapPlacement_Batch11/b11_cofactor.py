"""Cofactor support, exact weighting and sixteen within-terminal strata."""
from b11_common import *
import base64,zlib
import b9_t2 as prior
from b8_t1 import plan,setup,primes,SCALES
from b10_t2a import ceilings
def moments(m,prime):
    a=len(m); G=int(prime.sum()); u=m[~prime]; Q=int(u.sum())
    N=int(m.sum()); L=int(m@m); Lc=int(u@u)
    v=G*(a-G)*(a*L-N*N)
    floor=max(0,(G*N-isqrt(v)+a-1)//a) if a else 0
    assert floor<=N-Q
    return dict(a=a,G=G,N=N,Q=Q,P=N-Q,L=L,Lc=Lc,kappa=ratio((a-G)*Lc,Q*Q),floor=floor)
def geometric_probes(s,cfg,ps,bank,ks):
    lo=s*s+1;hi=(s+1)**2-1
    pp=ps[(ps>cfg['z'])&(ps<=cfg['c'])].astype(np.int64)
    result=[]
    for k in ks:
        pk=pp*k
        low=np.maximum(cfg['c']+1,(lo+pk-1)//pk)
        high=np.minimum(pk,hi//pk)
        if bank=='dense':high=np.minimum(high,cfg['cap']//pp)
        else:low=np.maximum(low,cfg['cap']//pp+1)
        ct=np.maximum(0,np.searchsorted(ps,high,'right')-np.searchsorted(ps,low))
        result.append([k,int(ct.sum())])
    return result
def study(history,mode):
    cfgs={S:plan(S,n) for S,n in SCALES}
    ps=primes(max(r['shell'] for r in history)+1,mode,setup())
    horizon=max(i['end'] for r in history for i in r['bands'])
    color=np.zeros(horizon+1,np.bool_);color[ps[:ps.searchsorted(horizon,'right')]]=True
    out=[]
    for r in history:
        s=r['shell'];cfg=cfgs[r['scale']]
        caps=ceilings(s,cfg,ps);bands=[];floors=[r['T']-r['A']-r['B']]*3
        for i in r['bands']:
            K=i['K']
            if K==1:continue
            tag=i['bank'];cap=caps[tag][1];a0=K|1
            group='above' if K>cap else 'terminal' if cap<i['end'] else 'bulk'
            end=min(cap+1,i['end']);n=max(0,(end-a0+1)//2)
            raw=zlib.decompress(base64.b64decode(i['multiplicities_u32le']))
            assert sig(raw)==i['address_multiplicity_sha256']
            vec=np.frombuffer(raw,'<u4');assert not np.any(vec[n:])
            m=vec[:n].astype(np.int64);col=color[a0:a0+2*n:2]
            assert len(m)==len(col)==n
            z=moments(m,col);assert (z['N'],z['P'],z['Lc'])==(i['N'],i['P'],i['L2_comp'])
            row=dict(bank=tag,K=K,end=end,Kmax=cap,group=group,**z)
            higher=z['floor']
            if group=='terminal':
                sub=[];wgt=Fraction();recip=Fraction()
                for j in range(16):
                    l=n*j//16;h=n*(j+1)//16
                    v=moments(m[l:h],col[l:h]);sub.append(dict(start=a0+2*l,stop=a0+2*h,**v))
                    if v['N']:
                        w=Fraction(v['N'],v['a'])
                        wgt+=(v['a']-v['G'])*w;recip+=v['Lc']/w
                row['strata']=sub
                row['weighted16']=str(wgt*recip/z['Q']**2) if z['Q'] else None
                row['weighted_exact']='1' if z['Q'] else None
                higher=sum(v['floor'] for v in sub)
                row['split_floor']=higher
                ks=sorted({a0,a0+2*(n//2),a0+2*(n-1)})
                row['probes']=geometric_probes(s,cfg,ps,tag,ks)
                assert all(m[(k-a0)//2]==v for k,v in row['probes'])
            for j,f in enumerate([z['floor'],higher,max(z['floor'],higher)]):floors[j]+=f
            bands.append(row)
        assert max(floors)<=r['prime_count']
        out.append(dict(s=s,scale=r['scale'],T=r['T'],A=r['A'],B=r['B'],W=r['prime_count'],
                        mask=r['physical_mask_sha256'],floors=floors,bands=bands))
    return out
def build():
    return study(prior.run('native'),'native')
def audit(frozen):
    # A separate segmented Eratosthenes pass reads only physical shell endpoints.
    tru=prior.run('audit')
    old=verified_prior(B9,'t2')
    assert study(old,'audit')==frozen
    for a,b in zip(tru,frozen,strict=True):
        assert (a['shell'],a['prime_count'],a['physical_mask_sha256'])==(b['s'],b['W'],b['mask'])
    return dict(soundness_violations=0,shells=len(tru),addresses=sum(r['s'] for r in frozen),
                bands=sum(len(r['bands']) for r in frozen),geometric_checks=sum(len(b.get('probes',[])) for r in frozen for b in r['bands']))


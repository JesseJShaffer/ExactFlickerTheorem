"""Verify frozen search certificates and regenerate W1 checksums' inputs."""
import warnings
from post_budget import *
from verify import check,independent_generation,factor
from cap_check import run as caps
from bridge import bridge
from fractions import Fraction as F
from scipy.optimize import OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)

def verify_log(path):
    z=json.loads(path.read_text());n,w,k,p=z['N'],z['W'],z['universe'],z['parameter']
    assert z['evidence_class']=='RETROSPECTIVE_CONTROL'
    if 'direct_high_primal' in z:
        from cap_check import fac,raw
        from collections import Counter
        src=json.loads((BASE/'witnesses'/z['low_incidence_source']).read_text())
        assert src['receipt']['universe']==k=='OMEGA3' and src['receipt']['minimum']=='0'
        low=sum(F(t)*logprice(n,int(s))[1] for s,t in src['x'].items())
        hi=F();mom=Counter();law={int(s):F(t) for s,t in z['direct_high_primal'].items()}
        den=lcm(*(v.denominator for v in law.values()))
        for s,v in law.items():
            assert v>0 and s!=-1 and gcd(abs(s),w)==1
            om,ds=fac(abs(s),n)
            if s>0:assert om>=3 and s<=n*n+2*n
            else:assert 2<=-s<=n
            for d in ds:mom[d]+=int(v*den)
            hi+=v*logprice(n,s)[0]
        assert all(mom[d]==t*den for d,t in raw(n,w).items())
        bl,bh=Bint(n,w);assert low<bl<=bh<hi and z['lower']==z['upper']=='0'
        return
    if 'trim_incidence_law' in z:
        src=json.loads((BASE/'witnesses'/z['trim_incidence_law']).read_text());assert src['receipt']['universe']=='OMEGA3' and src['receipt']['minimum']=='0'
        law={int(s):F(v) for s,v in src['x'].items()};bl,bh=Bint(n,w)
        hi=sum(v*logprice(n,s)[0] for s,v in law.items())
        lo=sum(v*logprice(n,s)[1] for s,v in law.items() if s>0 or len(factor(-s,n))<3)
        assert lo<bl<=bh<hi and z['lower']==z['upper']=='0'
        return
    if 'complement_laws' in z:
        from cap_check import raw,fac
        from collections import Counter
        ext={int(k):int(v) for k,v in z['complement'].items()};c=Counter();ll=hh=F()
        assert n==32768 and w==2 and k=='OMEGA3'
        for s,m in ext.items():
            assert m>0 and s%3==0 and gcd(abs(s),2)==1
            omega,ds=fac(abs(s),n)
            if s>0:assert n*n<s<=n*n+2*n and omega>=3
            else:
                assert 2<=-s<=n
                lo,hi=logprice(n,s);ll+=F(m*lo,SCALE);hh+=F(m*hi,SCALE)
            for d in ds:c[d]+=m
        r6=raw(n,6);assert all(c[d]+r6.get(d,0)==v for d,v in raw(n,w).items())
        laws=[json.loads((BASE/f).read_text()) for f in z['complement_laws']]
        bl,bh=Bint(n,w)
        assert F(laws[0]['charge_interval'][1])+hh<F(bl,SCALE)<=F(bh,SCALE)<F(laws[1]['charge_interval'][0])+ll
        assert F(z['upper'])==F(z['lower'])==0
        return
    if 'gear_laws' in z:
        lo,hi,om=interval(n,k,p);bl,bh=Bint(n,w)
        ss=[json.loads((BASE/fs).read_text()) for fs in z['gear_laws']]
        assert len(ss)==2 and F(ss[0]['charge_interval'][1])<F(bl,SCALE)<=F(bh,SCALE)<F(ss[1]['charge_interval'][0])
        assert all(lo<int(s)<=hi for law in ss for s in law['law'] if int(s)>0)
        assert k!='OMEGA3' or all(law['universe']=='OMEGA3' for law in ss)
        assert F(z['lower'])==F(z['upper'])==0
        return
    if 'zero_from' in z:
        inner=json.loads((path.parent/z['zero_from']).read_text())
        assert F(inner['upper'])==F(z['lower'])==F(z['upper'])==0
        lo,hi,om=interval(n,k,p)
        for key in set(inner['x_lo'])|set(inner['x_hi']):
            s=int(key)
            if s>0:
                assert lo<s<=hi
                if om:assert len(factor(s,n))>=om
        return
    bl,bh=Bint(n,w)
    assert z['exact_B_interval']==[str(F(bl,SCALE)),str(F(bh,SCALE))]
    if 'union_generator' in z:
        opts=z['union_generator'];a,b,rr,keys,base=matrix(n,w,k,p,opts[0])
        for lim in opts[1:]:
            aa,_,_,kk,_=matrix(n,w,k,p,lim)
            a=sparse.hstack((a,aa[:,base:]),format='csc');keys=np.concatenate((keys,kk[base:]))
        assert not z['y_ticks66'] and z['charge_dual_ticks66']=='0' and F(z['upper'])==0
    else:a,b,rr,keys,_=matrix(n,w,k,p)
    jmap={int(s):j for j,s in enumerate(keys)}
    results=[]
    for lab in ['x_lo','x_hi']:
        law={jmap[int(s)]:F(zv) for s,zv in z[lab].items()}
        assert incidence(a,b,law)
        al=sum(v*logprice(n,int(keys[j]))[0] for j,v in law.items());ah=sum(v*logprice(n,int(keys[j]))[1] for j,v in law.items())
        results.append((al,ah,law.get(0,F())))
    (al,ah,at),(zl,zh,zt)=results;assert ah<bl<=bh<zl
    lm=F(bl-ah,zh-ah);lp=F(bh-al,zl-al)
    upper=max(at+q*(zt-at) for q in (lm,lp))
    y={int(j):int(v) for j,v in z['y_ticks66'].items()};rho=int(z['charge_dual_ticks66'])
    for j,s in enumerate(keys):
        ch=logprice(n,int(s))[1 if rho>=0 else 0]
        assert sum(y.get(i,0) for i in a.indices[a.indptr[j]:a.indptr[j+1]])*SCALE+rho*ch<=(QLOG*SCALE if j==0 else 0)
    lb=max(F(),F(sum(int(v)*y.get(i,0) for i,v in enumerate(b)),QLOG)+F(rho*(bl if rho>=0 else bh),QLOG*SCALE))
    assert F(z['lower'])==lb<=upper==F(z['upper'])

def main():
    seal();independent_generation()
    cells=sorted((BASE/'witnesses').glob('*.json'))
    for f in cells:assert check(f.name)
    post=sorted((BASE/'post').glob('*.json'))
    for f in post:verify_log(f)
    from gear_audit import audit
    from unit_bridge import run as units
    from summary import run as summary
    cp=audit();br=bridge()+units();ss=summary()
    print(f'W1 incidence {len(cells)} exact primal/dual or zero laws, budget {len(post)} directed controls ({ss}), cap {len(cp)} geometry/gear controls, bridge {len(br)} exact comparisons')
if __name__=='__main__':main()

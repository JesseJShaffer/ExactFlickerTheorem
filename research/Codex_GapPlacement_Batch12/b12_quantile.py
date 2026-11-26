"""Exact cofactor mass quantiles and prime-only top-k peeling."""
from b12_common import *
import base64,zlib
from b8_t1 import primes,setup
import b9_t2
DIVISORS=(4,8,16,32,64,128)
PEELS=(0,1,2,4,8)
def moment_floor(a,g,n,L):
    if not a:return 0
    return max(0,(g*n-isqrt(g*(a-g)*(a*L-n*n))+a-1)//a)
def prefix(x):
    v=np.empty(len(x)+1,np.int64);v[0]=0
    np.cumsum(x,dtype=np.int64,out=v[1:])
    return v
def choose_cuts(mass,F):
    # Every completed block passes the mass floor. A thin tail is joined to
    # its predecessor. A zero-mass block inherits None for concentration.
    n=len(mass)-1;end=int(mass[-1]);a=0;out=[0]
    while end-int(mass[a])>=2*F:
        b=int(mass.searchsorted(int(mass[a])+F))
        if end-int(mass[b])<F:break
        assert b>a
        out.append(b);a=b
    return out+[n]
def evaluate(m,col,start,terminal):
    sums=prefix(m);pg=prefix(col);qhits=prefix(np.where(col,0,m));squares=prefix(m*m)
    comp_sq=prefix(np.where(col,0,m*m))
    N=int(sums[-1]);a=len(m);G=int(pg[-1]);Q=int(qhits[-1]);L=int(squares[-1]);Lc=int(comp_sq[-1])
    base_floor=moment_floor(a,G,N,L)
    result=dict(a=a,G=G,N=N,Q=Q,L=L,Lc=Lc,baseline=ratio((a-G)*Lc,Q**2),floor=base_floor,grid=[])
    if not terminal:
        return result
    ids=np.flatnonzero(col)
    if len(ids):
        vals=m[ids]
        # Keep at most eight candidates by threshold, with stable physical-coordinate ties.
        kth=max(0,len(vals)-8)
        cutoff=np.partition(vals,kth)[kth]
        better=ids[vals>cutoff];ties=ids[vals==cutoff][:(8-len(better))]
        ids=np.r_[better,ties];ids=ids[np.lexsort((ids,-m[ids]))]
    picked=[(int(i),int(m[i])) for i in ids]
    def range_mom(l,h,peeled):
        ca=h-l;cg=int(pg[h]-pg[l]);cn=int(sums[h]-sums[l]);ll=int(squares[h]-squares[l])
        q=int(qhits[h]-qhits[l]);lc=int(comp_sq[h]-comp_sq[l])
        for x,v in peeled:
            if l<=x<h:ca-=1;cg-=1;cn-=v;ll-=v*v
        return [ca,cg,cn,ll,q,lc]
    for k in PEELS:
        peeled=picked[:k];credit=sum(v for i,v in peeled);modified=sums.copy() if k else sums
        if k:
            for i,v in peeled:modified[i+1:]-=v
        M=N-credit
        for div in DIVISORS:
            F=max(1,(M+div-1)//div);cuts=choose_cuts(modified,F);rs=[]
            weight=Fraction();energy=Fraction();peak=None;band_floor=credit
            for l,h in zip(cuts,cuts[1:]):
                ca,cg,n,ll,q,lc=range_mom(l,h,peeled)
                assert not M or n>=F
                fl=moment_floor(ca,cg,n,ll);band_floor+=fl
                if n:
                    weight+=Fraction((ca-cg)*n,ca);energy+=Fraction(lc*ca,n)
                if q:
                    c=Fraction((ca-cg)*lc,q*q)
                    peak=c if peak is None else max(peak,c)
                rs.append([l,h,ca,cg,n,ll,q,lc,fl])
            assert band_floor<=N-Q
            result['grid'].append(dict(divisor=div,mass_floor=F,k=k,used=len(peeled),strata=len(rs),
                geometric_weighted=str(weight*energy/Q**2) if Q else None,worst_local=str(peak) if peak is not None else None,
                peeled_credit=credit,split=band_floor,hybrid=max(base_floor,band_floor),
                cuts=[start+2*x for x in cuts],strata_sha=sig(encoded(rs))))
    result['top']=[[start+2*i,v] for i,v in picked]
    return result
def inputs():
    source=verified_prior(B9,'t2');clip=verified_prior(B11,'t2a')
    assert len(source)==len(clip)==128
    return source,clip
def study(mode):
    source,clip=inputs()
    horizon=max(b['end'] for r in source for b in r['bands'])
    ps=primes(horizon,mode,setup());col=np.zeros(horizon+1,np.bool_);col[ps]=True
    out=[]
    for raw,trim in zip(source,clip,strict=True):
        assert (raw['T'],raw['A'],raw['B'])==(trim['T'],trim['A'],trim['B'])
        conf={j['bank']+str(j['K']):j for j in trim['bands']}
        rows=[];scores={(d,k):raw['T']-raw['A']-raw['B'] for d in DIVISORS for k in PEELS}
        for i in raw['bands']:
            if i['K']==1:continue
            key=i['bank']+str(i['K']);r=conf[key];K=i['K'];start=K|1;end=r['end']
            buf=zlib.decompress(base64.b64decode(i['multiplicities_u32le']))
            assert sig(buf)==i['address_multiplicity_sha256']
            m=np.frombuffer(buf,'<u4');n=max(0,(end-start+1)//2)
            assert n<=len(m) and not np.any(m[n:])
            colors=col[start:start+2*n:2]
            # The attained arithmetic support supplies the terminal boundary.
            support=r['Kmax']
            tag='above' if K>support else 'terminal' if support<i['end'] else 'bulk'
            r0=evaluate(m[:n].astype(np.int64),colors,start,tag=='terminal')
            assert r0['baseline']==r['kappa'] and r0['floor']==r['floor']
            for t in r0['grid']:scores[t['divisor'],t['k']]+=t['hybrid']
            if not r0['grid']:
                for x in scores:scores[x]+=r0['floor']
            rows.append(dict(K=K,end=end,support=support,bank=i['bank'],group=tag,**r0))
        out.append(dict(s=raw['shell'],scale=raw['scale'],T=raw['T'],A=raw['A'],B=raw['B'],
            bands=rows,floors=[[*k,v] for k,v in scores.items()]))
    return out
def build():return study('native')
def audit(rows):
    assert study('audit')==rows
    old,clip=inputs();independent=b9_t2.run('audit')
    for a,b,c in zip(rows,independent,clip,strict=True):
        assert (a['s'],c['mask'])==(b['shell'],b['physical_mask_sha256'])
        assert max(v for d,k,v in a['floors'])<=b['prime_count']
    return dict(soundness_violations=0,shells=len(rows),bands=sum(len(r['bands']) for r in rows),
        odd_addresses=sum(r['s'] for r in rows),stratifications=sum(len(b['grid']) for r in rows for b in r['bands']))


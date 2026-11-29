from common15 import *
import mpmath as mp
import probe_grh34_s3_weil_toeplitz_all_dim as gram
from probe_grh44_complete_primeex_mellin_split_desert import kronecker_neg_d
def classes(limit):
    # Canonically reduced positive binary quadratic forms. Negative b is excluded on either boundary.
    h=np.zeros(limit+1,np.int32)
    for a in range(1,math.isqrt(limit//3)+1):
        for b in range(1,a+1,2):
            d=4*a*a-b*b
            if d>limit:continue
            h[d]+=1
            h[d+4*a::4*a]+=1 if b==a else 2
    fundamental=np.zeros(limit+1,bool);fundamental[3::4]=True
    for n in range(3,math.isqrt(limit)+1,2):fundamental[n*n::n*n]=False
    return h,np.flatnonzero(fundamental)
from matrix15 import run as matrices
def run():
    mp.mp.dps=65
    dec=lambda x:mp.nstr(x,58); limit=500000
    h,domains=classes(limit);raw=mp.mpf('0.24732');px=mp.zeta(2)*raw;lower=64*mp.pi**2
    passes=[];counts=[0,0];allL=hashlib.sha256();best=None
    for d0 in domains:
        d=int(d0);hn=int(h[d]);assert hn>0
        L=2*mp.pi*hn/((6 if d==3 else 2)*mp.sqrt(d))
        allL.update(f'{d},{hn}\n'.encode())
        if d<=lower:continue
        if best is None or L<best[0]:best=(L,d)
        if L<px:
            passes.append([d,hn,dec(L),bool(L<raw)]);counts[1]+=1;counts[0]+=L<raw
    # At v=8*pi/sqrt(D), the erfc argument is sqrt(n/4) for every D.
    N=720;weights=[];second=[]
    for n in range(1,N+1):
        x=mp.mpf(n)/4; a=mp.sqrt(x)
        weights.append(mp.erfc(a)/mp.sqrt(n))
        G2=(mp.diff(lambda s:mp.gammainc(s,x,mp.inf),mp.mpf('.5'))-
            mp.log(x)*mp.gammainc(mp.mpf('.5'),x,mp.inf))/mp.sqrt(mp.pi)
        second.append(G2/mp.sqrt(n))
    from sympy import mobius
    mu=[0]+[int(mobius(i)) for i in range(1,math.isqrt(N)+1)]
    comp=[]
    for d,hn,_,_ in passes:
        r=[0]*(N+1)
        for j in range(1,N+1):
            chi=kronecker_neg_d(d,j)
            for n in range(j,N+1,j):r[n]+=chi
        rp=[sum(mu[j]*r[n//(j*j)] for j in range(1,math.isqrt(n)+1) if n%(j*j)==0) for n in range(1,N+1)]
        assert min(rp)>=0
        v=8*mp.pi/mp.sqrt(d);scale=2*mp.root(d,4)/mp.sqrt(2)
        ordinary=2*hn*mp.sqrt(v);term=lambda a,w:scale*mp.fdot(a,w)
        comp.append(dict(D=d,v=dec(v),M1=dec(ordinary-term(r[1:],weights)),M2=dec(2*ordinary-term(r[1:],second)),
          MPX=dec(ordinary/mp.zeta(2)-term(rp,weights)),absolute_series_tail=dec(2*scale*mp.exp(-mp.mpf(N+1)/4)/(1-mp.exp(-mp.mpf(1)/4)))))
    verification=[]
    for d,hn,_,raw_pass in passes:
        if not raw_pass:continue
        grid=np.arange(d,dtype=np.int64);ch=np.ones(d,dtype=np.int64)
        for p in factors(d):
            x=np.arange(1,p,dtype=np.int64);c=-np.ones(p,dtype=np.int64);c[x*x%p]=1;c[0]=0;ch*=c[grid%p]
        assert -(grid@ch)==hn*d
        verification.append([d,hn])
    return dict(verified_class_sums=verification,domain=len(domains),eligible=int(sum(domains>float(lower))),class_table_sha=allL.hexdigest(),counts=counts,
      minimum=[best[1],dec(best[0])],thresholds=[dec(raw),dec(px)],lambda4_thresholds=[dec(mp.sqrt(mp.pi)*mp.erfc(mp.mpf('.5'))/4),dec(mp.zeta(2)*mp.sqrt(mp.pi)*mp.erfc(mp.mpf('.5'))/4)],passes=passes,comparisons=comp,series_terms=N,matrices=matrices())

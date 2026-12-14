"""Independent direct-division controls and complete-period quadratic checks."""
from fractions import Fraction as F
from math import isqrt,gcd,prod
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys,struct,json
import numpy as np
from spectrum import NAMES,HEADS,primes,Phase,S,interval
from handoff import certsqrt
HERE=Path(__file__).resolve().parent
def floor_pow(n,j,k):
    a,b=0,n+1
    while a+1<b:
        c=(a+b)//2
        if c**k<=n**j:a=c
        else:b=c
    return a
def geom(n):
    c=n*(n+1);lo=n*n+1;hi=(n+1)**2
    w=max(x for x in (2,6,30,210,2310,30030,510510) if x<=n)
    yield max(lo,c-2*isqrt(n)),min(hi,c+2*isqrt(n)+1)
    for i,j in [(2,3),(3,4),(7,8)]:
        width=floor_pow(n,i,j);start=c-width//2
        yield start,start+width
    start=(lo+w-1)//w*w;yield start,start+w
def mark(n,w,a,ps):
    hit=bytearray(w)
    for q in ps:
        if q>min(n,w):break
        j=(-a)%q;hit[j::q]=b'\1'*len(range(j,w,q))
    return w-sum(hit)
def controls(raw,medium,out):
    rows=np.memmap(raw,mode='r',dtype='<u4').reshape(-1,26)
    r=np.memmap(medium,mode='r',dtype='<u4').reshape(-1,5)
    maxn=len(rows)+1;assert maxn==1000000
    ph=Phase(maxn);ps=ph.ps
    bank=list(range(2,257))+[2**j for j in range(9,20)]+[100000,109735,917197,938928,1000000]
    verify=0
    for n in bank:
        for f,(a,b) in enumerate(geom(n)):
            w=b-a;heads=(97,251,997,isqrt(isqrt(n)));products=[prod(p for p in ps[:ph.pi[min(h,w)]]) for h in heads]
            count=[0]*4
            for q in ps[ph.pi[min(w,n)]:ph.pi[n]]:
                u=(a+q-1)//q
                if u*q<b:
                    for j,P in enumerate(products):count[j]+=gcd(u,P)==1
            assert count==list(rows[n-2,6+f*4:10+f*4])
            assert w==rows[n-2,1+f] and mark(n,w,a,ps)==r[n-2,f];verify+=1
    data=json.loads((HERE/'v24_column_digests.json').read_text())['sha256'];seen={}
    for f,tag in ((0,'pronic'),(4,'prim')):
        for j,h in enumerate([97,251,997]):
            seen[tag+'_h'+str(h)]=sha256(rows[:,6+f*4+j].tobytes()).hexdigest()
        seen[tag+'_medium']=sha256(r[:,f].tobytes()).hexdigest()
    assert seen==data
    result={'independent_geometry_rows':verify,'N_sample':bank,'h_charge_cell_checks':4*verify,'medium_counts_checked':verify,
            'v24_exact_column_matches':seen,'v24_cells_compared':8*len(rows)}
    out.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
def enumerate_tiny():
    # Freeze L=3, h=2, Q=11. Fix an even index (for pronic) or an even start.
    P=2;ps=[5,7,11];period=P*prod(ps);w=3;offsets=[-1,0,1]
    out={}
    for kind in ('pronic','translated'):
        freq=Counter();hitper=Counter()
        for t in range(0,period,P):
            C=t*(t+1) if kind=='pronic' else t
            m=sum(1 for q in ps for j in offsets if (C+j)%q==0 and gcd(C+j,P)==1)
            freq[m]+=1
        x=F(sum(k*v for k,v in freq.items()),sum(freq.values()))
        v=F(sum(k*k*u for k,u in freq.items()),sum(freq.values()))-x*x
        pqs=[]
        for q in ps:
            if kind=='pronic':
                nr=sum(1 for t in range(q) for j in offsets if gcd(j,P)==1 and (t*(t+1)+j)%q==0)
            else:nr=sum(gcd(j,P)==1 for j in offsets)
            pqs.append(F(nr,q))
        assert sum(pqs)==x and sum(a*(1-a) for a in pqs)==v
        poly=[F(1)]
        for p in pqs:
            z=[F(0)]*(len(poly)+1)
            for j,n in enumerate(poly):z[j]+=n*(1-p);z[j+1]+=n*p
            poly=z
        assert all(poly[i]==F(freq[i],sum(freq.values())) for i in range(len(poly)))
        out[kind]={'period':period,'head_condition':'even','histogram':dict(sorted(freq.items())),'mean':str(x),'variance':str(v)}
    return out
def phase_roots(raw,rootfile,out):
    n=1_000_000;w=4001;heads=[97,251,997,31]
    a,b=next(geom(n));ps=primes(n);row=np.memmap(raw,mode='r',dtype='<u4').reshape(-1,26)[-1]
    pmat=np.memmap(rootfile,mode='r',dtype='<u4').reshape(-1,5)
    assert list(pmat[:,0])==[p for p in ps if p>w]
    report={}
    for k,h in enumerate(heads):
        P=prod(p for p in ps if p<=h)
        U=sum(gcd(x,P)==1 for x in range(a,b))
        lo=hi=vl=vu=lr=ur=0
        for qq,rr in zip(pmat[:,0],pmat[:,k+1]):
            q=int(qq);r=int(rr)
            lo+=S*r//q;hi+=(S*r+q-1)//q
            vl+=S*r*(q-r)//(q*q);vu+=(S*r*(q-r)+q*q-1)//(q*q)
            lr+=S*U//q;ur+=(S*U+q-1)//q
        assert vu<lo
        report[str(h)]={'head_clear_slots':U,'C':int(row[6+k]),'pronic_mean':interval(lo,hi),'pronic_variance':interval(vl,vu),
                          'ordinary_translation_mean_on_fixed_head':interval(lr,ur),
                          'root_count_file_sha256':sha256(rootfile.read_bytes()).hexdigest()}
    out.write_text(json.dumps({'finite_period_tiny_crt':enumerate_tiny(),'pronic_one_million':report,'dyadic_bits':112},sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    if sys.argv[1]=='controls':controls(*map(Path,sys.argv[2:]))
    else:phase_roots(*map(Path,sys.argv[2:]))

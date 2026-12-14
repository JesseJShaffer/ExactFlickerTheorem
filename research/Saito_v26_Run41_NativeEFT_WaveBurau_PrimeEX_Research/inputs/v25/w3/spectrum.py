"""Exact phase-average charge for each window. Decisions use outward integer bounds."""
from array import array
from bisect import bisect_right
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import gzip
import json
import struct
import sys
import numpy as np

NMAX=1_000_000
S=1<<112
DEN=10**12
NAMES=('pronic_4sqrt','center_2_3','center_3_4','center_7_8','first_complete_primorial')
HEADS=('97','251','997','fourth_root')
ROW=struct.Struct('<26I')
def primes(end):
    mask=bytearray(b'\1')*(end+1); mask[:2]=b'\0\0'
    for p in range(2,isqrt(end)+1):
        if mask[p]: mask[p*p::p]=bytes(len(range(p*p,end+1,p)))
    return [j for j,b in enumerate(mask) if b]
class Phase:
    def __init__(self,last):
        self.ps=ps=primes(max(last,1000))
        self.pi=pi=array('I',[0])*(max(last,1000)+1)
        self.H=[0]
        self.dlo=[S];self.dhi=[S]
        for p in ps:
            pi[p]=1
            self.H.append(self.H[-1]+S//p)
            self.dlo.append(self.dlo[-1]*(p-1)//p)
            self.dhi.append((self.dhi[-1]*(p-1)+p-1)//p)
        for i in range(1,len(pi)):pi[i]+=pi[i-1]
    def charges(self,n,w):
        p=self.pi
        right=p[n]; left=p[min(w,n)]; count=right-left
        H=w*(self.H[right]-self.H[left]); Hup=H+w*count
        for h in (97,251,997,isqrt(isqrt(n))):
            k=p[min(h,w)]
            lo=H*self.dlo[k]>>112
            hi=(Hup*self.dhi[k]+S-1)>>112
            yield lo,hi
def score(a,c):
    # floor(10^12 Z^2) for center c/S, a is the physical charge.
    return (a*S-c)**2*DEN//(c*S)
def enclosure(a,lo,hi):
    if not hi: return None
    assert lo>0
    sl=score(a,lo);su=score(a,hi)
    # With A = a*S fixed, Z^2(c) is decreasing before A and increasing after A.
    zl=0 if lo<=a*S<=hi else min(sl,su)
    zh=max(sl,su)+1
    return zl,zh
def interval(x,y,d=S):
    return [str(Fraction(x,d)),str(Fraction(y,d))]
def signed_root(lo,hi,neg):
    # Inputs are directed bounds for DEN*Z^2; outward endpoints at 1e-6.
    l=isqrt(lo);u=isqrt(hi);u+=u*u<hi
    if neg:l,u=-u,-l
    return interval(l,u,10**6)
def format_peak(peak):
    if peak is None:return None
    z,t,n,w,c,lo,hi,neg=peak
    return {'N':n,'width':w,'placed_charge':c,'C_phase':interval(lo,hi),'signed_normalized':signed_root(z,t,neg),
            'symbolic_squared':'(C-C_phase)^2/C_phase, C_phase=L*prod_{p<=min(h,L)}(p-1)/p*sum_{L<q<=N}1/q'}
def make_smooth(last):
    r=array('I',range(last+2))
    for p in primes(31):
        for i in range(p,last+2,p):
            x=r[i]
            while x%p==0:x//=p
            r[i]=x
    return r
def new_summary():
    return dict(defined=0,zero_mean=0,threshold_exceedances=[0]*4,
                plus=None,minus=None,smooth=None,other=None,smooth_total=0,
                medium_translation_mean_nonpositive=0,first_nonpositive=None,
                million=None,minimum_centered_margin=None)
def use(s,key,peak):
    # Keep a physical lower-endpoint witness and the largest upper bound over ALL rows.
    prev=s[key]
    if prev is None or peak[0]>prev[0]:s[key]=peak
    bound=key+'_global_abs_squared_up_scaled'
    s[bound]=max(s.get(bound,0),peak[1])
def summarize(raw,out,compress=False):
    last=raw.stat().st_size//ROW.size+1
    ph=Phase(last);smooth=make_smooth(last);summary=[[new_summary() for _ in HEADS] for _ in NAMES]
    with raw.open('rb') as f:
        for expected,row in enumerate(ROW.iter_unpack(f.read()),2):
            n=row[0];assert n==expected
            smooth_center=smooth[n]==smooth[n+1]==1
            for fi,w in enumerate(row[1:6]):
                medium=ph.pi[min(n,w)];ml=w*ph.dlo[medium];mu=w*ph.dhi[medium]
                for j,(lo,hi) in enumerate(ph.charges(n,w)):
                    c=row[6+4*fi+j];s=summary[fi][j]
                    if not hi:
                        assert not c;s['zero_mean']+=1;continue
                    zl,zh=enclosure(c,lo,hi);sg=c*S<lo
                    if c*S>=lo and c*S<=hi:
                        assert zl==0
                    s['defined']+=1
                    for k in range(1,5):
                        threshold=k*k*DEN
                        if zl>threshold:s['threshold_exceedances'][k-1]+=1
                        elif zh>threshold:
                            # Extremely rare exact-bound comparisons get rational fallback.
                            h=(97,251,997,isqrt(isqrt(n)))[j]
                            C=exact_phase(ph.ps,n,w,h)
                            s['threshold_exceedances'][k-1]+=((c-C)**2>k*k*C)
                    peak=(zl,zh,n,w,c,lo,hi,sg)
                    use(s,'minus' if sg else 'plus',peak)
                    use(s,'smooth' if smooth_center else 'other',peak)
                    s['smooth_total']+=smooth_center
                    if mu<lo:
                        s['medium_translation_mean_nonpositive']+=1
                        if s['first_nonpositive'] is None:s['first_nonpositive']=n
                    elif ml<=hi:
                        h=(97,251,997,isqrt(isqrt(n)))[j]
                        eta=Fraction(w)
                        for p in ph.ps[:medium]:eta*=Fraction(p-1,p)
                        mark=eta<=exact_phase(ph.ps,n,w,h)
                        s['medium_translation_mean_nonpositive']+=mark
                        if mark and s['first_nonpositive'] is None:s['first_nonpositive']=n
                    margin=ml-hi
                    if s['minimum_centered_margin'] is None or margin<s['minimum_centered_margin'][0]:
                        s['minimum_centered_margin']=(margin,mu-lo,n)
                    if n==NMAX:s['million']={'C':c,'C_phase':interval(lo,hi),'signed_Z':signed_root(zl,zh,sg),
                                             'double_translation_margin':interval(ml-hi,mu-lo)}
    packed={}
    for i,name in enumerate(NAMES):
        packed[name]={}
        for j,h in enumerate(HEADS):
            s=summary[i][j]
            for key in ('plus','minus','smooth','other'):s[key]=format_peak(s[key])
            value=s['minimum_centered_margin']
            if value:s['minimum_centered_margin']={'N':value[2],'bounds':interval(*value[:2])}
            packed[name][h]=s
    output={'shell_domain':[2,last],'exact_charges':(last-1)*20,'row_layout':'5 widths, then 5 groups x 4 heads; charges packed as signed delta rows in little-endian int32',
            'raw_row_sha256':sha256(raw.read_bytes()).hexdigest(),'precision_scale':str(S),'Z2_extrema_grid_denominator':DEN,
            'thresholds_abs_z':[1,2,3,4],'smooth_definition':'both N and N+1 are 31-smooth','spectra':packed}
    if compress:
        contents=np.memmap(raw,dtype='<u4',mode='r').reshape(-1,26)[:,6:]
        prior=np.zeros((1,20),dtype='<i4')
        with open(out.parent/'charges.i32d.gz','wb') as stream:
            with gzip.GzipFile(fileobj=stream,filename='',mode='wb',mtime=0,compresslevel=1) as dest:
                for pos in range(0,len(contents),65536):
                    block=contents[pos:pos+65536].astype('<i4')
                    delta=np.diff(block,axis=0,prepend=prior)
                    dest.write(delta.astype('<i4',copy=False).tobytes());prior=block[-1:]
    out.write_text(json.dumps(output,sort_keys=True,indent=2)+'\n')
    return output
def exact_phase(ps,n,w,h):
    density=Fraction(w)
    for p in ps[:bisect_right(ps,min(h,w))]:density*=Fraction(p-1,p)
    return density*sum((Fraction(1,p) for p in ps[bisect_right(ps,w):bisect_right(ps,n)]),Fraction())
if __name__=='__main__':
    summarize(Path(sys.argv[1]),Path(sys.argv[2]),'--pack' in sys.argv)

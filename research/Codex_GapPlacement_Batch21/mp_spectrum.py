"""Independent directed 80/128-bit evaluation and exact Toeplitz enclosures."""
from shared import *
import gmpy2
import subprocess
from fractions import Fraction as F
from itertools import product
from concurrent.futures import ThreadPoolExecutor
import spectral

def gauss():
    def P(x):return (6435*x**8-12012*x**6+6930*x**4-1260*x*x+35)/128
    vals=[]
    # Decimal seeds are locators. Each rational bracket is validated by signs.
    for v in (-.9602898565,-.7966664774,-.5255324099,-.1834346425,.1834346425,.5255324099,.7966664774,.9602898565):
        lo=F(round(v*10**10)-2,10**10);hi=lo+F(4,10**10)
        assert P(lo)*P(hi)<0
        for _ in range(150):
            mid=(lo+hi)/2
            if P(lo)*P(mid)<0:hi=mid
            else:lo=mid
        from balls16 import iv,hull,ends
        iv.prec=190;x=hull(lo,hi)
        der=(51480*x**7-72072*x**5+27720*x**3-2520*x)/128
        wl,wh=ends(2/((1-x*x)*der*der))
        vals.append(' '.join(str(v) for v in (math.floor(lo*2**160),math.ceil(hi*2**160),math.floor(wl*2**160),math.ceil(wh*2**160))))
    return '\n'.join(vals)+'\n'

def frame(arg):
    H,M,shape,rule=arg;tables=[]
    for prec in (80,128):
        res=subprocess.run([str(HERE/'weil_mp'),str(H),str(M),shape,str(prec)],input=rule,text=True,capture_output=True,check=True)
        table=[list(map(int,line.split())) for line in res.stdout.splitlines()]
        assert len(table)==M and all(len(row)==10 for row in table)
        tables.append(table)
    first,second=tables
    assert all(x<=u<=v<=y for a,b in zip(first,second) for x,y,u,v in zip(a[::2],a[1::2],b[::2],b[1::2]))
    original=read(HERE/f'weil_{H}_{M}_{shape}.json')
    gram=[r[:2] for r in second];identity=[[10**26]*2]+[[0,0]]*(M-1)
    def common(a,b):return [max(a[0],b[0]),min(a[1],b[1])]
    def cross(old,new):
        for (x,y),(u,v) in zip(old,new):assert max(x*10**7,u)<=min(y*10**7,v)
    cross(original['gram'],gram)
    gr=common(original['gram_min'],spectral.mincert(gram,identity))
    out={}
    for k,d in enumerate(spectral.DS,1):
        cols=[r[2*k:2*k+2] for r in second]
        prior=original['rows'][str(d)]
        cross(prior['columns'],cols)
        raw=common(prior['raw'],spectral.mincert(cols,identity))
        mu=common(prior['mu'],spectral.mincert(cols,gram))
        if mu[0]>0:raw[0]=max(raw[0],mu[0]*gr[0]//spectral.SCALE)
        assert raw[0]<=raw[1] and mu[0]<=mu[1]
        out[d]=dict(raw=raw,mu=mu)
    return dict(H=H,M=M,shape=shape,gram=gr,rows=out,scale=spectral.SCALE,
        column_scale=10**26,columns128=second,hash80=hashlib.sha256(json.dumps(first).encode()).hexdigest())

def run():
    inc=Path(gmpy2.__file__).parent
    subprocess.run(['g++','-O3','-std=c++17','-I'+str(inc),str(HERE/'weil_mp.cpp'),'-o',str(HERE/'weil_mp'),'-l:libmpfr.so.6','-lgmp'],check=True)
    rule=gauss()
    if '--one' in sys.argv:return frame((27720,128,'Fejer',rule))
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(frame,[(*case,rule) for case in product((27720,360360),(128,192,256),spectral.SHAPES)]))
if __name__=='__main__':emit('weil_mp_one' if '--one' in sys.argv else 'weil_high_precision',run())


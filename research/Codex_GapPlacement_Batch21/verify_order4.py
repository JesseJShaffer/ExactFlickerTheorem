"""Standard-library integer receiver. Use python3 -I -B verify_order4.py order4.json."""
import json
import math
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

B20=Path(__file__).resolve().parent.parent/'Codex_GapPlacement_Batch20'
sys.path.insert(0,str(B20))
import verify_cert as old
if not __debug__:raise RuntimeError("Assertions are required")
S,X=old.S,old.X
H=16384

@lru_cache(None)
def terms(d):
    x,n,tail,mult=old.setup(d)
    return [(i,r*old.up(old.ceil(S*S,i))) for i,r in enumerate(old.coeff(d,n)) if i and r]

@lru_cache(None)
def scalar(d):
    lower=old.setup(d)[0]
    upper=old.ceil(2*(old.PL+1)*X*X,old.PU*(old.up(d*X*X)-1))
    i=math.isqrt(H*H*lower//X)
    j=old.up(old.ceil(H*H*upper,X))
    tab=table()
    # Decreasing F_k yields lower at the right mesh point, upper at the left.
    vals=[[tab[k][0][j],tab[k][1][i]] for k in (2,4)]
    return dict(x=[lower,upper],indices=[i,j],F2=vals[0],F4=vals[1],
                margin2=4*vals[0][0]-vals[1][1],reverse2=vals[1][0]-4*vals[0][1])
@lru_cache(1)
def table():return old.tables(H,6)

def ray():
    tab=table();i=H//256
    return dict(mesh=H,x=[1,65536],index=i,F4_lo=tab[4][0][i],F6_hi=tab[6][1][i],
                margin=4*tab[4][0][i]-tab[6][1][i])

@lru_cache(None)
def witness(d,mesh):
    assert old.fundamental(d)
    h=old.classnumber(d);row=old.endpoint(d,h,mesh,terms(d));s=scalar(d)
    assert min(row['lower'])>0 and s['x'][0]*65536>=X
    # Both integer comparisons underlying the continuum threshold:
    # L(1) >= 2*pi_lo*h/(w*sqrt_hi); sqrt(x) >= floor(sqrt(X*xlo))/X.
    w=6 if d==3 else 4 if d==4 else 2
    L=F(2*old.PL*h*X,w*old.PU*old.up(d*X*X))
    root=F(math.isqrt(X*s['x'][0]),X)
    continuum=F(9,2)/(L*root);K=2
    while 2**(2*K+1)<=continuum:K+=1
    residuals=[2*h*2**k*S*S-row['mult']*(b+row['tail'])-v*S
               for k,b,v in zip((0,2,4),row['debit'],row['lower'])]
    assert all(0<=v<S for v in residuals)
    return dict(endpoint=row,scalar=s,remainders=residuals,class_L_lower=str(L),
             sqrt_x_lower=str(root),continuum_upper=str(continuum),K=K,threshold=2**(2*K+1))

def packets():
    return {key:json.loads((B20/name).read_bytes())['records'] for key,name in (
        ('champions','t3_lean_champions_pack.json'),('blocks','t3_m4_lean_cert.json'),('deep','t3_deep_desert_cert.json'))}
def check(data):
    assert data['schema']=='Batch20RectCert.order4.v1' and data['scale']==S and data['x_scale']==X
    assert data['pi']==[old.PL,old.PL+1,old.PU] and data['ray']==ray() and ray()['margin']>0
    def atan(q):
        low=sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(24)),F())
        return low,low+F(1,49*q**49)
    a,b=atan(5);c,e=atan(239)
    assert F(old.PL,old.PU)<16*a-4*e<=16*b-4*c<F(old.PL+1,old.PU)
    source=packets()
    assert {k:len(v) for k,v in source.items()}=={'champions':71,'blocks':35,'deep':12}
    for group,refs in source.items():
        assert len(data[group])==len(refs)
        for r,z in zip(data[group],refs):
            d=z['D']
            assert r==witness(d,z['mesh']) and r['endpoint']==z
            if group=='champions':
                assert (r['scalar']['margin2']>0 if d!=300000007 else r['scalar']['reverse2']>0)
    return sum(map(len,source.values()))
if __name__=='__main__':
    print(check(json.loads(Path(sys.argv[1]).read_bytes())), 'rectangle packets verified')


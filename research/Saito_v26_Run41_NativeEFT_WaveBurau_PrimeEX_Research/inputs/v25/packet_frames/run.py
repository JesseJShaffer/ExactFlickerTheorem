"""Price the five phase mixtures and an equal mixture on each native pole-killed frame."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile
from mpmath.ctx_iv import MPIntervalContext

HERE = Path(__file__).resolve().parent
Q = 1 << 120
GRID = 1 << 20
iv = MPIntervalContext()
iv.prec = 192
def rat(fr):
    fr=F(fr)
    return iv.mpf(fr.numerator)/fr.denominator

def bounds(x):
    pair=[]
    for i,(negative,mantissa,exponent,_) in enumerate(x._mpi_):
        n=(-mantissa if negative else mantissa)*Q
        if exponent>=0: pair.append(n<<exponent)
        elif i: pair.append(-((-n)//(1<<(-exponent))))
        else: pair.append(n//(1<<(-exponent)))
    return pair

def kernel(t,zero):
    a4=rat(F(108545004448088962816729671235254725,83076749736557242056487941267521536))
    a3=rat(F(19,20)); mu=rat(F(857453,1000000)); us=rat(F(11,10))*t
    k3=(1+t+t**2/3)*iv.exp(-t)
    z=a4*t
    k4=(1+z+2*z**2/5+z**3/15)*iv.exp(-z)
    v=a3*t
    mix=(1+v+mu*v**2/3)*iv.exp(-v)
    sech=2/(iv.exp(t)+iv.exp(-t))
    sinh=rat(1) if zero else 2*us/(iv.exp(us)-iv.exp(-us))
    return [k3,k4,mix,sech,sinh,(k3+k4+mix+sech+sinh)/5]

def price(exe, rows):
    words=''.join(f'{l} {u}\n' for mat in rows for l,u in mat)
    result=subprocess.run([str(exe)],input=words,text=True,capture_output=True,check=True)
    status={-1:'NON_PD',0:'UNRESOLVED',1:'PD'}
    out=[]
    for line in result.stdout.splitlines():
        n,d,w,dr,*edges=map(int,line.split())
        p=dict(dim=n,D=status[d],W=status[w],D_minus_R=status[dr])
        if d==1:
            l,h,ml,mh=edges
            p.update(rho_ticks=[max(-h,-mh),max(-l,-ml)],min_W_ticks=[GRID+l,GRID+h],
                     max_signed_R_ticks=[-mh,-ml],min_signed_R_ticks=[l,h])
        out.append(p)
    return out

def qform(lags,x):
    lower=upper=0
    for i,a in enumerate(x):
        for j,b in enumerate(x):
            lo,hi=lags[abs(i-j)]
            lower+=a*b*(lo if a*b>=0 else hi)
            upper+=a*b*(hi if a*b>=0 else lo)
    return [lower,upper]

def run():
    data=json.loads((HERE.parent/'w1/receipt.json').read_bytes())
    names=['K3_unit','K4_Pell_upper','K2_K3_ERH16','SECH1','USINH_11_10','equal_five']
    out=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'certify'
        subprocess.run(['c++','-O2','-std=c++17',str(HERE/'certify.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for f in data['anchors']:
            B=f['anchor']
            k=[kernel(j*iv.log(B)/67,j==0) for j in range(64)]
            for i,name in enumerate(names):
                rows=[]
                for field in ['D','R']:
                    rows.append([bounds(iv.mpf([rat(F(lo,Q)).a,rat(F(hi,Q)).b])*v[i]) for (lo,hi),v in zip(f[field],k)])
                out.append(dict(B=B,kernel=name,frames=price(exe,rows),
                       fixed_vector_1221_D_ticks=qform(rows[0],[1,2,2,1]),
                       fixed_vector_1221_R_ticks=qform(rows[1],[1,2,2,1])))
    return dict(grid=GRID,lag_grid=str(Q),normalization='T_ij = k((i-j)log(B)/67), k(0)=1', frames=out)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    b=(json.dumps(run(),sort_keys=True,indent=1)+'\n').encode()
    dst=HERE/'results.json'
    if args.write: dst.write_bytes(b)
    elif dst.read_bytes()!=b:raise SystemExit('packet frame replay mismatch')
    print('288 pole-killed packet frames checked')

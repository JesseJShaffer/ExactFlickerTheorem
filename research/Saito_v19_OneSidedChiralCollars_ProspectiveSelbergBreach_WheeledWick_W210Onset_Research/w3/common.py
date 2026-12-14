from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path
import json, os, subprocess, tempfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
NAMES=('uniform','tent','quadratic')
def dump(path,obj):
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
@cache
def binary(name):
    sources=sorted(HERE.glob('*.hpp'))+[HERE/'native_v17.cpp',HERE/(name+'.cpp')]
    key=sha256(b''.join(p.read_bytes()for p in sources)).hexdigest()[:18]
    exe=Path(tempfile.gettempdir())/('v19_wick_'+name+'_'+key)
    if not exe.exists():
        with tempfile.TemporaryDirectory() as td:
            f=Path(td)/'main'
            subprocess.run(['g++','-O3','-std=c++17',str(HERE/(name+'.cpp')),'-o',str(f)],check=True)
            os.replace(f,exe)
    return str(exe)
T=1<<176
def ceil(n,d):return -((-n)//d)
def unitlog(a,b):
    # 70 terms at |(a-b)/(a+b)| <= 1/3, plus a geometric remainder.
    x=a-b;y=a+b
    lo=x*T//y;hi=ceil(x*T,y);low=high=0
    for j in range(70):
        low+=2*lo//(2*j+1);high+=ceil(2*hi,2*j+1)
        lo=lo*x*x//(y*y);hi=ceil(hi*x*x,y*y)
    return low,high+ceil(2*hi*y*y,141*(y*y-x*x))
@cache
def log(a):
    k=a.bit_length()-1
    l,h=unitlog(a,1<<k);l2,h2=unitlog(2,1)
    return l+k*l2,h+k*h2
def ratio_log(a,b):
    x,y=log(a);u,v=log(b)
    return [str(x*T//v),str(ceil(y*T,u))]

"""Price raw B7 physical splines using the additive prime-power raster."""
import shutil,subprocess,tempfile
from pathlib import Path
from arch import DS,HS,S,Z,iv,ln,exp,shape,dot,sub
def run():
    here=Path(__file__).resolve().parent
    bounds=[exp(iv(18*h)) for h in HS]
    tops=[a//S for a,b in bounds]
    assert all(t==b//S for t,(a,b) in zip(tops,bounds))
    lines=[' '.join(map(str,tops))]
    lines+=['%d %d'%ln(iv(1+__import__('fractions').Fraction(i,1024))) for i in range(1025)]
    cc=shutil.which('g++') or shutil.which('clang++')
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'raster'
        subprocess.run([cc,'-O3','-std=c++17',str(here/'prime_raster.cpp'),'-lgmpxx','-lgmp','-o',exe],check=True)
        out=iter(subprocess.check_output([exe],input='\n'.join(lines)+'\n',text=True).splitlines())
    by={}
    for idx,h in enumerate(HS):
        b,count=map(int,next(out).split()); assert b==idx
        for D in DS:
            moment=[]
            for limb in range(18):
                row=iter(map(int,next(out).split())); moment.append(list(zip(row,row)))
            vals=[]
            for k in range(15):
                x=Z
                for s in range(18):
                    x=sub(x,dot([iv(2*q) for q in shape(s,k,h)],moment[s]))
                vals.append(x)
            by[D,h]=(tops[idx],count,vals)
    return by

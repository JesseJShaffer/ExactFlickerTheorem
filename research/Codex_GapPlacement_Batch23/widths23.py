"""Centered whole-width clips. Keep independent physical wave quotients and chiral lanes."""
from fractions import Fraction
from hashlib import sha256
from math import factorial,isqrt
import subprocess
import numpy as np
from gold_factors23 import SHIFTS,merge
from native23 import WORK,build,receipt,source_path

WIDTHS=(840,2310,30030,510510,9699690)
def centered(F,W):
    a=(3*F-4*W+7)//8
    a+=1-a%2
    b=a+W-2
    assert 3*F-4*W<=8*a<3*F-4*W+16 and 8*b<3*F+4*W<=8*(b+2)
    return a,b

def clips(n):
    for r in range(0,12,2):
        for d in SHIFTS:
            F=factorial(n)+r+d
            for W in WIDTHS:
                a,b=centered(F,W)
                yield r,d,F,W,a,b

class Sheets:
    def __init__(self,path,spans,dtype='<u8'):
        array=np.memmap(path,dtype=dtype,mode='r');i=0;self.sheets=[];self.hashes=[]
        for a,b in spans:
            length=(b-a)//2+1;s=array[i:i+length];i+=length
            self.sheets.append((a,b,s));self.hashes.append([a,b,sha256(s).hexdigest()])
        assert i==len(array)
    def get(self,a,b):
        for lo,hi,s in self.sheets:
            if lo<=a<=b<=hi:
                assert (a-lo)%2==0 and (b-lo)%2==0
                return s[(a-lo)//2:(b-lo)//2+1]
        raise ValueError('Missing physical source interval')

def six(l,h):
    L=l==0;U=h==0
    win=int(np.count_nonzero(L&U));nl=int(np.count_nonzero(L));nu=int(np.count_nonzero(U));c=len(l)
    cc=int(np.count_nonzero(~L&~U));assert nl+nu-c+cc==win
    return [c,nl,nu,nl-win,cc,win]

def statistics(l,h,mid):
    q=h>mid;stock=int(np.count_nonzero((l==0)&((h==0)|q)))
    supply=int(np.count_nonzero(q&((l==0)|(l>29))))
    return six(l,h)+[stock,supply]

def pieces(F,a,b,A):
    cur=a
    while cur<=b:
        upper=F-cur;tl,rl=divmod(cur,A);tu,ru=divmod(upper,A)
        assert tu==F//A-tl-int(rl>F%A) and ru==(F%A-rl)%A
        last=min(b,cur+2*((A-1-rl)//2),cur+2*(ru//2))
        yield cur,last,tl,tu,int(rl>F%A)
        cur=last+2

def compute(n,exe,gaps):
    spans=[]
    for r,d,F,W,a,b in clips(n):
        if W==WIDTHS[-1]:spans.extend([(a,b),(F-b,F-a)])
    spans=merge(spans)
    inp=WORK/f'wide{n}.in';out=WORK/f'wide{n}.bin'
    inp.write_text(''.join(f'{a} {(b-a)//2+1} {isqrt(b)}\n' for a,b in spans))
    subprocess.run([exe,inp,gaps,out],check=True)
    src=Sheets(out,spans);rows=[]
    for r,d,F,W,a,b in clips(n):
        assert 4*a>F and b<F//2 and W==b-a+2
        l=src.get(a,b);h=src.get(F-b,F-a)[::-1];mid=isqrt(F//2)
        sumrow=[0]*8;ledger=[]
        for lo,hi,tl,tu,borrow in pieces(F,a,b,W):
            i=(lo-a)//2;j=(hi-a)//2+1
            for lane in (1,3):
                k=i+((lane-lo)%4)//2
                ll=l[k:j:2];hh=h[k:j:2]
                v=statistics(ll,hh,mid);sumrow=[x+y for x,y in zip(v,sumrow)]
                endpoints=[]
                if len(ll):
                    x=a+2*k
                    for arm,p in ((x,int(ll[0])),(F-x,int(hh[0]))):
                        owner=p or arm;u,rem=divmod(arm,owner);assert rem==0 and (not p or p*p<=arm)
                        endpoints.append([owner,u,rem])
                ledger.append([tl,tu,borrow,lane,(F-lane)%4,v,endpoints])
        assert sumrow==statistics(l,h,mid)
        supply=sumrow[-1];rows.append(dict(n=n,rail=r,d=d,F=F,W=W,clip=[a,b],sums=sumrow,
                  ratio=str(Fraction(sumrow[-2],supply)) if supply else None,ledger=ledger))
    print('verified width transition',n,flush=True)
    return dict(n=n,sheets=src.hashes,rows=rows)

if __name__=='__main__':
    exe=build('wide23');gaps=source_path()
    receipt('widths23',dict(fields=['window','P_lower','P_upper','miss','CC','PA_PA','stock','supply'],
                            levels=[compute(n,exe,gaps) for n in (20,21,22)]))

from post_budget import *
from cap_check import inspect
import sys
def gear_refs():
    for n,w,prefix in [(32768,6,'heron_'),(8192,2,'smallheron_')]:
        for kind in ('OMEGA3','BUF'):
            fs=sorted(BASE.glob(prefix+kind+'_[0-9]*.json'));assert len(fs)==2
            cases=[('OMEGA3',0)] if kind=='OMEGA3' else [('BUF',p) for p in (4,8,16,32)]+[('SYM',p) for p in [2,4,8,16,32,64,128]]
            for k,p in cases:
                f=BASE/'post'/f'{n}_{w}_{k}_{p}.json'
                if f.exists():continue
                lo,hi,om=interval(n,k,p)
                laws=[json.loads(ff.read_text()) for ff in fs]
                if not all(lo<int(s)<=hi for law in laws for s in law['law'] if int(s)>0):continue
                f.write_text(json.dumps({'N':n,'W':w,'universe':k,'parameter':p,'evidence_class':'RETROSPECTIVE_CONTROL','lower':'0','upper':'0','gear_laws':[ff.name for ff in fs]},separators=(',',':'))+'\n')

def solve_inner(n,w):
    f=BASE/'post'/f'{n}_{w}_OMEGA3_0.json'
    if f.exists():return
    l=n*n;u=l+2*n;bl,bh=Bint(n,w)
    opts=[(1,6*n,3),(l-12*n,u,3)]
    a,b,rr,keys,base=matrix(n,w,'OMEGA3',0,opts[0])
    aa,_,_,kk,_=matrix(n,w,'OMEGA3',0,opts[1])
    a=sparse.hstack((a,aa[:,base:]),format='csc');keys=np.concatenate((keys,kk[base:]))
    o=span(a,b,keys,lambda s:logprice(n,s),bl,bh,tm=75)
    if o and F(o['upper'])==0:
        o['lower']='0';o['down_tick66']='0';o['y_ticks66']={};o['charge_dual_ticks66']='0'
        o.update(N=n,W=w,universe='OMEGA3',parameter=0,union_generator=opts,evidence_class='RETROSPECTIVE_CONTROL',exact_B_interval=[str(F(bl,SCALE)),str(F(bh,SCALE))])
        f.write_text(json.dumps(o,separators=(',',':'))+'\n')
if __name__=='__main__':
    from fractions import Fraction as F
    seal();gear_refs()
    for n in [2048,4096,8192,16384,32768]:
        for w in ([2,6,30] if n<=4096 else [2,6]):solve_inner(n,w)

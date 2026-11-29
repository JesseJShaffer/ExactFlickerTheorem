"""Fold physical source products onto both donor banks without target primality reads."""
from shared import *
import ctypes
import numpy as np
from fibres18 import segment
from goldbach import TILES

def source_sheet(first,last,ps):
    (p,e,species),_=segment(first,last,ps)
    n=first+2*np.arange(len(e),dtype=np.int64)
    hits=(e>0)&(p<=n[:,None]//p)
    first_hit=np.where(hits[:,0],p[:,0],0)
    gpf=p[np.arange(len(n)),(e>0).sum(axis=1)-1]
    assert np.array_equal(first_hit==0,species==1)
    return first,first_hit,gpf,species,hits.sum(axis=1)

def take(sheet,addresses):
    i=(addresses-sheet[0])//2
    assert (i>=0).all() and (i<len(sheet[1])).all()
    return [s[i] for s in sheet[1:]]

def dispersion(a,stock,offers,w,m):
    key=(a//w-a[0]//w)*(m//2)+(a%m)//2
    h=np.bincount(key[stock],minlength=int(key[-1])+m)
    v=np.bincount(key[offers],minlength=len(h));active=h>0
    v=v[:len(h)];delta=h[active]-v[active]
    return [int(np.maximum(delta,0).sum()),int((delta<=0).sum()),len(delta),int(max(delta,default=0))]

def run():
    base=read(B20/'t4.json')['rows'];out=[]
    for n in range(10,20):
        old=[r for r in base if r['n']==n];width=max(r['width'] for r in old)
        g=(n-1)*(n-2)//2;start=10081;E0=math.factorial(n)
        ps=common20.history.primes(math.isqrt(E0+10+max(r['d'] for r in old)))
        lower=source_sheet(start,start+width+2*g,ps[:np.searchsorted(ps,math.isqrt(start+width+2*g),'right')])
        for d in [0,*dict.fromkeys(r['d'] for r in old)]:
            lo=E0+d-start-width-2*g
            sheet=source_sheet(lo,E0+d+10-start,ps)
            if d==0:prior=sheet;continue
            for row in (r for r in old if r['d']==d):
                E,A=row['E'],row['A'];F=E+d;M=F//2;y=row['y']
                a=np.arange(start,start+row['width']+2*g,2,dtype=np.int64)
                left=take(lower,a)[0]==0;u=a[g:-g]
                oldown=take(prior,E-a[:-g])[0];full=take(sheet,F-a[g:])
                hit,great,species,multiplicity=(col[:-g] for col in full)
                win=left[g:]&(full[0]==0)
                # Only source-owned products, donor states, and physical copies enter these bounds.
                h=left[g:-g]&(oldown[g:]==0)
                rel=left[g:-g]&(oldown[g:]!=0)&(np.gcd(E-u,d)==1)
                bands=[(hit>0)&(hit<=29),(hit>29)&(hit<=y),hit>y]
                assert np.array_equal(sum(x.astype(int) for x in bands),hit>0)
                cand=h|rel; head=bands[0]|bands[1]
                assert not (h&rel).any()
                phase,slot=np.divmod(F-u,A);owner=np.where(hit>0,hit,F-u)
                cof,rem=np.divmod(F-u,owner)
                assert np.all(phase*A+slot==cof*owner+rem) and np.all(rem==0)
                assert np.all((great>=owner)) and np.all((hit==0)==(multiplicity==0))
                coord=np.column_stack([phase,slot,cof,rem,owner,great,species,u%4,(F-u)%4])
                grids=hashlib.sha256(coord.astype('<i8').tobytes()).hexdigest()
                sub=(2*(M-u)<M)
                assert np.array_equal(sub,2*(F-u)<3*M)
                charts=[]
                for (w,m),ref in zip(TILES,row['tiles']):
                    vals=[dispersion(u,b&~head,bands[2],w,m) for b in (h,rel)]
                    assert sum(v[0] for v in vals)==ref['joint'][2]
                    # Keep only offers physically colliding with the respective bank.
                    exact=[dispersion(u,b&~head,bands[2]&b,w,m) for b in (h,rel)]
                    tight=sum(v[0] for v in exact)
                    assert tight==int((cand&(hit==0)).sum())==sum(row['middle'][i] for i in (0,2))
                    charts.append([w,m,sum(v[0] for v in vals),sum(v[1] for v in vals),
                        sum(v[2] for v in vals),tight,sum(v[1] for v in exact),max(v[3] for v in vals)])
                N=len(win);l=int(left[g:].sum());up=int((full[0]==0).sum());pp=int(win.sum())
                omc=[N,l,up,l-pp,N-l-up+pp,pp];assert omc==row['omc'][1]
                assert pp==tight+int(win[-g:].sum())
                assert sum(c for fiber in row['tensor'] for _,c in fiber)==len(a)
                out.append(dict(n=n,E=E,d=d,A=A,y=y,cut=math.isqrt(F),range=[int(u[0]),int(u[-1])],
                    sub=int(sub.sum()),sub_wins=int((sub&cand&(hit==0)).sum()),grid=grids,
                    band_counts=[int(b.sum()) for b in bands],charts=charts,omc=omc,
                    phi_middle=tight,j=int(win[-g:].sum()),source_reserve=[int((bank&(hit==0)).sum()) for bank in (h,rel)]))
        print('apertures',n,flush=True)
    return out
if __name__=='__main__':emit('goldbach',run())


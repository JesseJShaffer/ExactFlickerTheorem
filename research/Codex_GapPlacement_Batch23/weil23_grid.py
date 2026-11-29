"""Independent source inventory, joint-anchor reflection, and chiral weighted-column replay."""
from weil23_columns import *
import json
import hashlib
import numpy as np
from math import isqrt
from interval18 import Box,exactiv,I,iv,logints,sqrtbox
from screen18 import character
import weil

def catalog(h):
    sieve=np.ones(h,dtype=bool);sieve[:2]=False
    for p in range(2,isqrt(h-1)+1):
        if sieve[p]:sieve[p*p::p]=False
    ps=np.flatnonzero(sieve)
    entries=[]
    for v in ps[:ps.searchsorted(isqrt(h-1),'right')]:
        p=int(v);n=p*p;e=2
        while n<h:
            entries.append((n,p,e));n*=p;e+=1
    pn,pp,pe=np.array(entries,dtype=np.int64).T
    n=np.concatenate((ps,pn));idx=n.argsort()
    return n[idx],np.concatenate((ps,pp))[idx],np.concatenate((np.ones(len(ps),dtype=np.int64),pe))[idx]

def inventory(high,cat):
    n,p,e=[v[:cat[0].searchsorted(high)] for v in cat];f=high-1
    out={}
    for disc in DS:
        a=27720*(163 if disc==-163 else 1)
        t,r=np.divmod(n,a);u,rem=np.divmod(n,p)
        tt,rr=np.divmod(f-n,a);br=(r>f%a).astype('int64')
        assert np.all(p*u+rem==n) and not np.any(rem)
        assert np.all(tt==f//a-t-br) and np.all(n+tt*a+rr==f)
        ch0=character(disc,p)
        ch=np.where(e%2,ch0,ch0*ch0)
        z=np.column_stack((t,r,u,rem,p,e,tt,rr,br,ch,n%4))
        cells=[]
        for pp in (t==0,t>0):
            cells.append([[[int(m.sum()),int(ch[m].sum())] for q in (0,1,2,3)
                           for m in [pp&(n%4==q)&de]] for de in (e==1,e%2==0,(e>1)&(e%2==1))])
        assert sum(cnt for pre in cells for de in pre for cnt,signed in de)==len(n)
        out[str(disc)]=dict(anchor=a,borrows=int(br.sum()),physical_count=len(n),group=cells,
                             digest=hashlib.sha256(z.astype('<i8').tobytes()).hexdigest())
    return out

def run(replay=False):
    dimensions=(128,256,384,512)
    caps={horizon(key,m) for key,hi in MODELS.items() for m in dimensions if m<=hi}|{27720}
    cat=catalog(max(caps))
    grids={str(h):inventory(h,cat) for h in sorted(caps)}
    n,p,e=cat;log=logints(n);weight=2*log/(Box(e)*sqrtbox(Box(n)))
    chis={}
    for d in DS:
        base=character(d,p)
        chis[d]=np.where(e%2,base,base*base)
    checked={}
    for key,m in MODELS.items():
        h=horizon(key,m);end=int(n.searchsorted(h))
        w=exactiv(width(key)); coeff=weil.coeff(w)
        c=0
        for shape in SHAPES:
            cols=read_table(key,shape,m);g,arch=weil.arch_columns(shape,w,m,coeff,fine=False)
            # Cross-check the head, every quarter of every prefix, and last lag in each prefix.
            js={j for size in dimensions if size<=m for j in (0,1,2,3,size//4,size//2,3*size//4,size-1)}
            for j in sorted(js):
                k=min(end,int(log.u.searchsorted(max(0,((j-3)*w).l))))
                l=min(end,int(log.l.searchsorted(((j+3)*w).u,'right')))
                term=weil.translate(shape,log[k:l]/w,j,coeff)*w*weight[k:l] if l>k else Box(np.array([]))
                for d,dc in zip(DS,COLS):
                    a=27720*(163 if d==-163 else 1)
                    nn=n[k:l];signed=term*chis[d][k:l]
                    total=Box(0)
                    for pre in (nn<a,nn>=a):
                        for lane in range(4):
                            total=total+signed[pre&(nn%4==lane)].total()
                    base=arch[int(d<0)][j]+g[j]*exactiv(iv.ln(I(abs(d))))
                    lo,hi=(base-total).ints(10**26);x,y=cols[j][2*dc:2*dc+2]
                    assert max(x,lo)<=min(y,hi);c+=1
                x,y=cols[j][:2];lo,hi=g[j].ints(10**26);assert max(x,lo)<=min(y,hi);c+=1
        checked[key]=c
    data=(json.dumps(dict(grid=grids,independent_signed_column_intersections=checked,
            group_order=['prefix or tail','e=1 or positive even e or odd e>1','n mod 4','count and signed chi']),
            sort_keys=True,separators=(',',':'))+'\n').encode()
    put(HERE/'weil23_grid.json',data,replay)
    print('weil23_grid.json',sum(checked.values()),hashlib.sha256(data).hexdigest(),flush=True)

if __name__=='__main__':run('--replay' in sys.argv)

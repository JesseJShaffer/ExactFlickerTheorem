"""Square-cutoff physical records on both Goldbach banks, conserved wave by wave."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import factorial, gcd, isqrt, prod
import hashlib
import subprocess
import numpy as np
from common22 import WORK, build, receipt, sources
SHIFTS=(2,24,5040,2310,factorial(11))
CHARTS=[(w,m) for w in (60,240,840,2310,4620,30030) for m in (30,210)]

def layouts(n):
    base=factorial(n);g=(n-1)*(n-2)//2
    with localcontext() as ctx:
        ctx.prec=80
        widths={}
        for A,c in ((840,8),(2310,32)):
            t=c*Decimal(base).ln()**2/A
            if abs(t-round(t))<Decimal('1e-60'):raise ValueError('Width needs higher precision')
            widths[A]=A*(int(t)+1)
    w=max(widths.values())+2*g+4
    intervals={}
    for native in (False,True):
        m,org=(3,1) if native else (0,10081)
        intervals.setdefault(m,[]).append((org,org+w))
        for d in (0,*SHIFTS):
            intervals.setdefault(8-m,[]).append((d-org-w,d-org+10))
    sheets=[]
    for m,spans in sorted(intervals.items()):
        merged=[]
        for left,right in sorted(spans):
            if merged and left<=merged[-1][1]+2:merged[-1][1]=max(merged[-1][1],right)
            else:merged.append([left,right])
        sheets.extend((m,a,(b-a)//2+1) for a,b in merged)
    return base,g,widths,sheets

def make(n,exe,gaps):
    E,g,widths,sheets=layouts(n);bounds=WORK/f'gold{n}.in';out=WORK/f'gold{n}.bin';stage=WORK/f'gold{n}.stages'
    root=isqrt(E+max(SHIFTS)+10)
    cuts={isqrt((E+d+r)//2) for d in SHIFTS for r in range(0,12,2)}
    if len(cuts)!=1:raise ValueError('Harmonic square-root seam varies within this factorial')
    bounds.write_text(f'{n} {root} {cuts.pop()}\n'+''.join(f'{m} {a} {b}\n' for m,a,b in sheets))
    subprocess.run([str(exe),str(bounds),str(gaps),str(out),str(stage)],check=True)
    return sheets,out,stage

def cube(x):
    a,b=0,1<<((x.bit_length()+2)//3)
    while a+1<b:
        m=(a+b)//2
        if m**3<=x:a=m
        else:b=m
    return b if b**3<=x else a

def catalog(n):
    sheets,out,stage=make(n,build('gold22'),sources())
    stages=[list(map(int,s.split())) for s in stage.read_text().splitlines()]
    if any(not (a<=b and 0<lo<=hi<=5*10**17 and count>0) for a,b,lo,hi,count in stages):
        raise ValueError('Uncertified harmonic stage')
    raw=np.fromfile(out,dtype='<u8').reshape((-1,5))
    base,g,widths,_=layouts(n);chunk={};offset=0;provenance=[]
    for m,low,length in sheets:
        x=m*(base//8)+low;data=raw[offset:offset+length];offset+=length
        chunk.setdefault(m,[]).append((low,low+2*(length-1),data))
        provenance.append([x,length,hashlib.sha256(data.tobytes()).hexdigest()])
    if offset!=raw.shape[0]:raise ValueError('Incomplete factor catalog')
    def take(m,low,length):
        for a,b,tab in chunk[m]:
            if a<=low and low+2*(length-1)<=b:
                i=(low-a)//2
                return tab[i:i+length]
        raise ValueError('Physical copy outside source sheets')
    rows=[];spot=[]
    for native in (False,True):
        m,org=(3,1) if native else (0,10081)
        low=m*(base//8)+org
        for rail in range(0,12,2):
            E=base+rail
            for d in SHIFTS:
                target=E+d;M=target//2;top=isqrt(M)
                for A,width in widths.items():
                    length=(width+2*g)//2
                    lrows=take(m,org,length);lower=lrows[:,0]
                    old=take(8-m,rail-org-2*(length-1),length)[::-1]
                    new=take(8-m,rail+d-org-2*(length-1),length)[::-1]
                    i=np.arange(length,dtype=np.int64);mid=slice(g,-g)
                    u=low+2*g;diff=2*i[mid]-2*g
                    i1=lower[mid];p0=old[mid,0];p=new[mid,0]
                    if native and not (4*low>target and 2*(low+2*(length-1))<=E):raise ValueError('Non-native donor')
                    # Proper-owner zero denotes a prime. A square-root pass is sufficient.
                    held=(i1==0)&(p0==0)
                    rel=(i1==0)&(p0!=0)&(np.gcd((E-u)%d-diff,d)==1)
                    success=p==0;cut=cube(target-u);head=(p!=0)&(p<=cut);tail=p>cut
                    charts=[]
                    for w,mod in CHARTS:
                        key=((u%w+diff)//w)*(mod//2)+((u%mod+diff)%mod)//2
                        charts.append([w,mod,*dispersion(key,held,rel,head,tail)])
                    exact=int(((held|rel)&success).sum())
                    if any(c[3]!=exact for c in charts):raise ValueError('Bank reserve mismatch')
                    def omc(l,h):
                        L=l==0;U=h==0;win=int((L&U).sum());nm=len(l)
                        return [nm,int(L.sum()),int(U.sum()),int(L.sum())-win,int((~L&~U).sum()),win]
                    before=omc(lower[:-g],old[:-g,0]);after=omc(lower[g:],new[g:,0])
                    entering=omc(lower[-g:],new[-g:,0])[-1];exiting=omc(lower[:g],old[:g,0])[-1]
                    if after[-1]!=exact+entering or before[-1]!=int(held.sum())+exiting:raise ValueError('Ratchet')
                    # Preserve all six transfer groups, fine species and both uncancelled endpoint signs.
                    lsp=lrows[:,4]&255;osp=old[:,4]&255;nsp=new[:,4]&255
                    signs=(((low%4+2*i)%4==3).astype(np.uint64)*4+
                           (((E-low)%4-2*i)%4==3).astype(np.uint64)*2+
                           (((target-low)%4-2*i)%4==3).astype(np.uint64))
                    def tensor(l,o,v,sign):
                        code=((l*16+o)*16+v)*8+sign
                        k,counts=np.unique(code,return_counts=True)
                        return list(zip(k.tolist(),counts.tolist()))
                    dest=(i1==0)&success
                    groups=[tensor(lsp[mid][mask],osp[mid][mask],nsp[mid][mask],signs[mid][mask])
                            for mask in (held&dest,held&~dest,~held&dest,~held&~dest)]
                    absent=np.full(g,15,dtype=np.uint64)
                    groups.extend([tensor(lsp[:g],osp[:g],absent,signs[:g]),
                                   tensor(lsp[-g:],absent,nsp[-g:],signs[-g:])])
                    if sum(c for grp in groups for k,c in grp)!=length:raise ValueError('Incomplete fine tensor')
                    # Stage input, two single clears, joint loss, survivors on the same address set.
                    stages_out=[]
                    ends=[29,*[q[1] for q in stages]]
                    live=np.ones(len(p),bool)
                    for last in ends:
                        l=(i1==0)|(i1>last);r=(p==0)|(p>last)
                        n0=int(live.sum());lc=int((live&l).sum());uc=int((live&r).sum());cc=int((live&~l&~r).sum())
                        live &= l&r
                        k=int(live.sum())
                        if k!=lc+uc-n0+cc:raise ValueError('Joint credit')
                        stages_out.append([n0,lc,uc,cc,k])
                    if int(live.sum())!=exact:raise ValueError('Stages and banks disagree')
                    # W_M has lower prime and both arms clear of all proper owners <= sqrt(M).
                    common=(i1==0)&((p==0)|(p>top))
                    screened=(p>top)&((i1==0)|(i1>29))
                    any_top=p>top
                    nw,no=int(common.sum()),int(screened.sum())
                    ratio=None if no==0 else str(F(nw,no))
                    raw_top=int(any_top.sum())
                    split_counts=[int(((i1==0)&(p==0)&((u%4+diff)%4==j)).sum()) for j in (1,3)]
                    if sum(split_counts)!=exact:raise ValueError('PA-PA chiral split')
                    rows.append(dict(n=n,rail=rail,d=d,A=A,width=width,low=u,native=native,cut=isqrt(target),mid=top,
                      omc=[before,after],banks=[int(held.sum()),int(rel.sum()),exiting,entering],reserve=exact,
                      chiral=split_counts,charts=charts,stages=stages_out,top=[nw,raw_top,no,ratio],tensor=groups))
                    if A==840 and ((native and d==2310) or (not native and d==2)):
                        spot.append([native,rail,d,*omc(lower[:32],new[:32,0])])
    print('factorial rows',n,len(rows),flush=True)
    return dict(n=n,rows=rows,stages=stages,source_sheets=provenance,spot=spot)

def dispersion(key,held,release,head,tail):
    coarse=tight=saturated=occupied=0
    for bank in (held,release):
        stock=bank&~head
        size=int(key.max())+1
        h=np.bincount(key[stock],minlength=size);sel=h>0
        v=np.bincount(key[tail],minlength=size)
        local=np.bincount(key[bank&tail],minlength=size)
        coarse+=int(np.maximum(h[sel]-v[sel],0).sum())
        tight+=int((h[sel]-local[sel]).sum())
        saturated+=int((h[sel]==local[sel]).sum());occupied+=int(sel.sum())
        if (local>h).any():raise ValueError('Offer outside physical stock')
    return coarse,tight,saturated,occupied

def main():
    rows=[catalog(n) for n in (20,21,22)]
    M=844;L=727;U=31**2
    if L+U!=2*M or not (4*L>2*M and gcd(L,6469693230)==1 and 31>isqrt(M)):raise ArithmeticError
    receipt('gold22',dict(factorials=rows,local_counterexample=[M,L,U,31,1,1],
       continuum=['14.51927','14.51941']))
if __name__=='__main__':main()

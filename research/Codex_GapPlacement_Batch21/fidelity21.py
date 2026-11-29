"""Decode the historical factors only for the independent structural comparison."""
from shared import *
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import numpy as np
from gold19 import unpack
import subprocess

def fine(e):
    k=(e==1).sum(axis=1);even=((e>0)&(e%2==0)).sum(axis=1)
    cube=((e>=3)&(e%2==1)).sum(axis=1);shared=((e>=5)&(e%2==1)).sum(axis=1)
    sq=e.sum(axis=1).astype(int)-k-3*cube
    return np.select([(k+even+cube)==0,(even+cube)==0,(k+cube)==0,(k+even)==0,
        cube==0,even==0,k==0],[0,np.where(k==1,1,2),np.where(even==1,np.where(sq==2,3,4),5),
        np.where(cube==1,np.where(shared==0,6,np.where(sq==2,7,8)),9),10,11,12],default=13)

def prefixes():
    P=HERE.parent/'PrefixGoal';v=read(P/'finite_prefix_nodes.json');rows=[]
    for fam,ds in v['rows'].items():
        for degree,r in ds.items():
            d=int(degree);margins=[]
            for j,(p,q) in enumerate(r['nodes']):
                signed=[(-1)**(d-j)*math.comb(d,k)*p**k*q**(d-k) for k in range(d+1)]
                margin=sum(min(a*x,a*y) for a,(x,y) in zip(signed,v['boxes'][fam]))
                assert margin>0 and margin==r['lower_numerators'][j]
                margins.append(margin)
            rows.append([fam,d,len(margins),min(margins)])
    subprocess.run([sys.executable,'-B',str(P/'reuse_audit.py'),'--check'],check=True)
    scale=v['scale'];moment=[F(x*math.factorial(26),math.factorial(13)*scale) for x in v['boxes']['chi12'][13]]
    assert F(1413262,1000)<moment[0]<=moment[1]<F(1413265,1000)
    assert all(round(x*10**9)==1413262874269 for x in moment)
    # Each positive theta source occurs once with its actual sign and Gaussian power.
    groups={}
    for family,power,period in [('xi',12,1),('chi4',3,4),('chi12',1,12)]:
        terms=[]
        for n in range(1,v['last_source']+1):
            t,r,u,rem=grid(n,12,period)
            sign=1 if family=='xi' else (0 if n%2==0 else (-1)**(n//2)) if family=='chi4' else (1 if n%12 in (1,11) else -1 if n%12 in (5,7) else 0)
            terms.append([t,r,u,rem,sign,n if family=='chi4' else 1,power*n*n])
        groups[family]=terms
    sys.path.insert(0,str(P))
    from moment_certificates import finite_kernels
    from balls16 import iv,I,pt,ends
    iv.prec=260
    checks=[]
    for u in map(F,('0','1/8','1/2','1','2')):
        h=iv.exp(pt(u)/2);z=iv.pi*iv.exp(2*pt(u))/12
        ref=finite_kernels(pt(u));values=[]
        for j,fam in enumerate(('xi','chi4','chi12')):
            by_wave={}
            for t,r,uu,rem,sign,amp,exponent in groups[fam]:
                n=12*t+r
                if z.a*n*n>=512:continue
                coef=sign*amp
                if fam=='xi':
                    x=12*z*n*n;coef=4*x*x-6*x
                by_wave[t]=by_wave.get(t,I(0))+coef*iv.exp(-z*exponent)
            val=sum(by_wave.values(),I(0))*(2*h if fam=='xi' else 4*h**3 if fam=='chi4' else 4*h)
            a,b=ends(val-ref[j]);assert a<=0<=b
            values.append([math.floor(ends(val)[0]*10**30),math.ceil(ends(val)[1]*10**30)])
        checks.append([str(u),values])
    return dict(rows=rows,moment=list(map(str,moment)),theta=groups,kernel_comparison=checks)

def core():
    b18=B20.parent/'Codex_GapPlacement_Batch18';b19=B20.parent/'Codex_GapPlacement_Batch19'
    sets=[read(b18/'t4_fibres.json')['segments'],read(b19/'t4.json')['segments18'],read(B20/'t4_factor_extension.json')]
    old=read(B20/'t4.json')['rows'];new=read(HERE/'goldbach.json');out=[];cache={}
    for v,r in zip(sorted(old,key=lambda v:(v['n'],v['E'],v['d'],v['A'])),sorted(new,key=lambda v:(v['n'],v['E'],v['d'],v['A']))):
        n,E,d,A=(r[k] for k in ('n','E','d','A'));seg=sets[0 if n<18 else n-17]
        def arm(name,addresses):
            key=(n,name)
            if key not in cache:
                p,e,s=unpack(seg[name]);x=seg[name]['first']+2*np.arange(len(e),dtype=np.int64);f=fine(e)
                assert np.array_equal(np.isin(f,[3,4,5]),(e%2==0).all(axis=1))
                assert np.all(x[np.isin(f,[3,4,5])]%4==1) and np.array_equal(f==1,s==1)
                cache[key]=(s,f,((e>0)&(p<=x[:,None]//p)).sum(axis=1))
            i=(addresses-seg[name]['first'])//2
            return [t[i] for t in cache[key]]
        g=(n-1)*(n-2)//2;a=10081+2*np.arange(v['width']//2+g,dtype=np.int64)
        l,fl,lm=arm('lower',a);u,fu,um=arm(f'{n}-0',E-a[:-g]);b,fb,bm=arm(f'{n}-{d}',E+d-a[g:])
        was=(l[g:-g]==1)&(u[g:]==1);now=(l[g:-g]==1)&(b[:-g]==1)
        masks=[was&now,was&~now,~was&now,~was&~now]
        def tensor(a,l,u,b,mask):
            a,l,u,b=[w[mask] for w in (a,l,u,b)]
            h=(((((a%12*30+a%30)*16+l)*16+u)*16+b)*2+(a%4==1))*4+2*((E-a)%4==1)+((E+d-a)%4==1)
            ids,count=np.unique(h,return_counts=True)
            return [[int(i),int(c)] for i,c in zip(ids,count)]
        def project(l,u,b):
            t=[tensor(a[g:-g],l[g:-g],u[g:],b[:-g],m) for m in masks]
            t.append(tensor(a[:g],l[:g],u[:g],np.full(g,15),np.ones(g,bool)))
            t.append(tensor(a[-g:],l[-g:],np.full(g,15),b[-g:],np.ones(g,bool)))
            return t
        assert project(l,u,b)==v['tensor']
        ft=project(fl,fu,fb)
        assert sum(c for t in ft for _,c in t)==len(a)
        code=(lm[g:]*32+bm)*2+a[g:]%4//2;z,c=np.unique(code,return_counts=True)
        poly=[[int(i//64),int(i//2%32),int(i%2),int(v)] for i,v in zip(z,c)]
        assert sum(z for l,u,c,z in poly if l+u==0)==r['omc'][-1]
        win=(lm[g:]==0)&(bm==0);assert win.sum()==r['omc'][-1]
        out.append(dict(E=E,d=d,A=A,tensor=ft,void_poly=poly,omc=r['omc']))
    anchors=[];cases=[(math.factorial(19),math.factorial(19)+2),(210,420),(2310**2,2310**2+6),(4*30030,120120),(30,60)]
    for A,E in cases:
        checks=[]
        for p in (2,3,5,7,11,17,31,127):
            for e in (1,2,3,5):
                m=p**e;g=math.gcd(A,m);T=m//g
                for r in (0,1,5,17,E%A):
                    if (E-r)%g:continue
                    inv=pow(A//g,-1,T);beta=((E-r)//g%T)*inv%T
                    assert (A*beta+r-E)%m==0
                    if g==1:assert beta==((-r%m)*inv+(E%m)*inv)%m
                    checks.append([p,e,r,beta,T])
        anchors.append([A,E,checks])
    square_ladder=[]
    for W in (6,30,210,2310,30030):
        M=4*W;units=[x for x in range(1,M,6) if math.gcd(x,M)==1]
        squares={x*x%M for x in units};s=sum(W%p==0 for p in (2,3,5,7,11,13))
        assert len(squares)*2**s==len(units);square_ladder.append([M,len(units),len(squares)])
    return dict(apertures=out,F37=anchors,square_ladder=square_ladder,
        model_b_square_backbone=str(sum(F(1,n**4) for n in range(1,100,2))-1))
if __name__=='__main__':emit('fidelity',dict(core=core(),prefix=prefixes()))


"""Classify physical release, entrant and block fibers before comparing predictive caps."""
from common19 import *
from fibres18 import segment, inv_table
from balls16 import *
from t4gen import ladder
from collections import Counter
import base64,zlib
def phases(addr,A,off,f,e):
    # For the lower arm addr = a. For the upper arm addr is also the donor a.
    tl,r=np.divmod(addr,A);ticks=compatible=0
    for i in range(f.shape[1]):
        powp=np.ones(len(addr),np.int64)
        for j in range(1,int(e[:,i].max())+1):
            keep=e[:,i]>=j
            powp[keep]*=f[keep,i];v=powp[keep];g=np.gcd(A,v);step=v//g
            phase=off-r[keep];assert np.all(phase%g==0)
            assert np.all(((A//g)*tl[keep]-phase//g)%step==0)
            ticks+=len(v)
            # Solve (A/g)*shift = 6/g (mod v/g) using the small modulus A/g.
            for div in np.unique(g):
                if 6%div:continue
                m=A//int(div);b=6//int(div);T=step[g==div]
                k=(-b*inv_table(m)[T%m])%m if m>1 else 0
                q,res=np.divmod(T,m)
                ds=k*q+(b+k*res)//m
                assert np.all(m*(ds-k*q)-b==k*res)
                compatible+=len(T)
    return ticks,compatible


def unpack(z):
    def data(key,typ):return np.frombuffer(zlib.decompress(base64.b64decode(z[key])),typ).reshape(z['n'],z['columns'])
    p=data('p_le_i64_zlib64','<i8');e=data('depth_u8_zlib64','u1')
    return p,e,np.where(e.max(axis=1)>1,0,(e>0).sum(axis=1))
def run():
    old=upstream('t4');full=upstream('t4_fibres')
    groups={};records=[];extra_segments={}
    lower=unpack(full['segments']['lower'])
    shifts=(2,24,5040,2310,math.factorial(11));lo=10081
    archive={(v['E'],v['A'],v['d']):v for v in old['rows']}
    for n in range(10,19):
        E0=math.factorial(n);gap=(n-1)*(n-2)
        sizes=[(A,A*math.ceil(ends(c*iv.ln(I(E0))**2/A)[1])) for A,c in ((840,8),(2310,32))]
        ps=primes(math.isqrt(E0+max(shifts)+10))
        if n==18:
            lower,extra_segments['lower']=segment(lo,lo+gap+max(w for A,w in sizes)-2,ps)
        cutsfn=kernel('b19_caps').caps;ii=ctypes.c_int64;p=ctypes.c_void_p
        cutsfn.argtypes=[ii,ii,ii,ii,p,p,ii,p,p];cutsfn.restype=None
        for d in (0,*shifts):
            if n<18:
                z=full['segments'][f'{n}-{d}'];groups[d]=(z['first'],unpack(z))
            else:
                start=lo+(gap if d else 0);first=E0+d-start-max(w for A,w in sizes)+2
                upper,extra_segments[f'{n}-{d}']=segment(first,E0+d+10-start,ps)
                groups[d]=(first,upper)
        for A,width in sizes:
         for E in range(E0,E0+12,2):
          for d in shifts:
            a=np.arange(lo,lo+width+gap,2,dtype=np.int64);g=gap//2
            l=lower[2][(a-lo)//2];left=l==1
            def arm(delta,addrs):
                first,s=groups[delta];ix=(E+delta-addrs-first)//2;return s[0][ix],s[1][ix],s[2][ix]
            p0,e0,u0=arm(0,a[:-g]);p1,e1,u1=arm(d,a[g:])
            ow=left[:-g]&(u0==1);nw=left[g:]&(u1==1)
            H=int(ow[g:].sum());K=int(ow[:g].sum())
            a0=a[g:-g];before=ow[g:];after=nw[:-g]
            rel=~before&after;keep=before&after;block=before&~after
            masks=[keep,block,rel,~before&~after];stats=[int(m.sum()) for m in masks]
            J=int(nw[-g:].sum());Rr=stats[2];B=stats[1]
            assert int(nw.sum())==H-B+Rr+J and H-B==stats[0]
            relsources=Counter(map(int,p0[g:,0][rel]));newowners=Counter(map(int,p1[:-g,0][block]))
            assert all(d%p for p in newowners) and all(d%p for p in relsources)
            relgcd=Counter(map(int,np.gcd(E-a0[rel],d)))
            if d==2:assert all(x==1 for x in relgcd)
            def tensor(a,l,u0,u1,mask):
                a=a[mask];l=l[mask];u0=u0[mask];u1=u1[mask]
                k=(((((a%12*30+a%30)*16+l)*16+u0)*16+u1)*2+(a%4==1))*4+2*((E-a)%4==1)+((E+d-a)%4==1)
                val,cnt=np.unique(k,return_counts=True);return list(zip(map(int,val),map(int,cnt)))
            ten=[tensor(a0,l[g:-g],u0[g:],u1[:-g],m) for m in masks]
            # Absent arm has reserved species 15 at crossings.
            ten+=[tensor(a[:g],l[:g],u0[:g],np.full(g,15),np.ones(g,bool)),tensor(a[-g:],l[-g:],np.full(g,15),u1[-g:],np.ones(g,bool))]
            if n==18:
                uu=E+d-int(a[g]);root=math.isqrt(uu)
                cc=np.array([base.root(uu,3),root//2,19*root//20],np.int64);caps=np.zeros((3,4),np.int64)
                stock=np.ascontiguousarray(before,np.uint8)
                cutsfn(E,d,int(a[g]),len(stock),stock.ctypes.data,ps.ctypes.data,len(ps),cc.ctypes.data,caps.ctypes.data)
                cap=[[int(y),*map(int,row)] for y,row in zip(cc,caps[:,:3])]
                tick=[phases(a[g:],A,off,pp,ee) for off,pp,ee in ((0,lower[0][g:g+len(nw)],lower[1][g:g+len(nw)]),(E+d,p1,e1))]
            else:
                z=archive[E,A,d];assert [H,K,B,Rr,J]==[z[k] for k in ('H','K','B','R','J')]
                cap=[row[:4] for row in z['caps']]
                tick=next(v['ticks'] for v in full['windows'] if v['segment']==f'{n}-{d}' and v['E']==E+d and v['A']==A)
            if n<18:
                cc=np.array([c[0] for c in cap],np.int64);caps=np.zeros((3,4),np.int64)
                stock=np.ascontiguousarray(before,np.uint8)
                cutsfn(E,d,int(a0[0]),len(stock),stock.ctypes.data,ps.ctypes.data,len(ps),cc.ctypes.data,caps.ctypes.data)
            assert caps[:,:3].tolist()==[row[1:] for row in cap]
            bound=[int(v[3]) for v in caps]
            assert all(B<=h+u<=h+v for (y,h,raw,v),u in zip(cap,bound))
            eligible=np.ascontiguousarray(left[g:-g] & (u0[g:]!=1) & (np.gcd(E-a0,d)==1),np.uint8)
            cc=np.asarray([u[0] for u in cap],np.int64);released_cap=np.zeros((3,4),np.int64)
            cutsfn(E,d,int(a0[0]),len(eligible),eligible.ctypes.data,ps.ctypes.data,len(ps),cc.ctypes.data,released_cap.ctypes.data)
            bank=int(eligible.sum());floors=[max(0,bank-int(t[0])-int(t[2])) for t in released_cap]
            stronger=[bank-int(t[0])-int(t[3]) for t in released_cap]
            assert all(b<=s<=Rr for b,s in zip(floors,stronger))
            assert all(0<=v<=Rr for v in floors) and int((eligible.astype(bool)&after).sum())==Rr
            for y,h,raw,v in cap:assert h==sum(c for p,c in newowners.items() if p<=y) and B<=h+v<=h+raw
            def omc(live,up):
                n=len(up);l=int(live.sum());u=int((up==1).sum());w=int((live&(up==1)).sum())
                return [n,l,u,l-w,n-l-u+w,w]
            # Signed rational pincer for releases and entrants on the new sheet.
            signed=[]
            for ax in (a0[rel],a[-g:][nw[-g:]]):
                lb=ub=0
                for x in map(int,ax):
                    v=(1 if x%4==1 else -1)*(1 if (E+d-x)%4==1 else -1)*10**60;den=(x*(E+d-x))**2
                    lb+=v//den;ub+=-((-v)//den)
                signed.append([lb,ub])
            records.append(dict(n=n,d=d,A=A,E=E,width=width,H=H,K=K,B=B,R=Rr,J=J,retained=stats[0],release_gcd=sorted(relgcd.items()),release_bank=bank,release_caps=released_cap.tolist(),release_floors=floors,release_union_floors=stronger,old_tail_union_caps=bound,
                release_owners=sorted(relsources.items()),block_owners=sorted(newowners.items()),caps=cap,tensor=ten,ticks=tick,weights=signed,OMC=[omc(left[:-g],u0),omc(left[g:],u1)]))
    return dict(rows=records,segments18=extra_segments,ladder18=ladder(math.factorial(18)+2,[5,7,11,13]),inherited_ladders=old['ladders'],tensor_order=['retain','block','release','neither','removed interval','entering interval'])
if __name__=='__main__':run_mode('t4',run)


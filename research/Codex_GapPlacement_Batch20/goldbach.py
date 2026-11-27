"""Quotient-only predictor followed by a separately decoded destination audit."""
from common20 import *
from collections import Counter
from balls16 import I,iv,ends
from fibres18 import segment
from gold19 import unpack
from t4gen import ladder

SHIFTS=(2,24,5040,2310,math.factorial(11))
TILES=[(w,r) for w in (60,240,840,2310) for r in (30,210)]
def make_placements(lo,n,d,y,ps):
    fn=kernel('quotients').place;p=ctypes.c_void_p
    fn.argtypes=[ctypes.c_int64,ctypes.c_int,ctypes.c_int64,ctypes.c_int64,p,ctypes.c_int,p,p,p,p];fn.restype=None
    cols=[np.zeros(n,np.uint8) for _ in range(4)]
    # Each prime divisor of these five shifts is at most 11.
    assert d in SHIFTS and y>=11
    fn(lo,n,d,y,ps.ctypes.data,len(ps),*(v.ctypes.data for v in cols))
    return cols
def bucket(a,bank,head,offers,w,r):
    idx=(a//w-a[0]//w)*(r//2)+(a%r)//2
    active=bank&(head==0);h=np.bincount(idx,weights=active).astype(np.int64)
    headloss=int(bank.sum()-active.sum());raw,fix,full=offers
    data=[]
    for v in (raw,fix,full):
        coarse=int(v[h[idx]>0].sum())
        vv=np.bincount(idx,weights=(v>0)).astype(np.int64);used=h>0
        hh=h[used];vv=vv[used];cap=int(np.minimum(hh,vv).sum())
        pairs,cnt=np.unique(np.column_stack([hh,vv]),axis=0,return_counts=True)
        hist=[[int(x),int(y),int(c)] for (x,y),c in zip(pairs,cnt)]
        data.append([coarse,cap,int(active.sum())-cap,int((vv>=hh).sum()),len(hh),hist])
    assert all(data[j+1][1]<=data[j][1] for j in (0,1))
    return [int(bank.sum()),headloss,int(raw.sum()),int(fix.sum()),int(full.sum()),data]
def omc(left,spp):
    u=spp==1;n=len(u);l=int(left.sum());up=int(u.sum());w=int((left&u).sum())
    return [n,l,up,l-w,n-l-up+w,w]
def chiralmass(a,n):
    # Lower/upper masses by physical arm, and positive/negative pair lanes.
    scale=10**60;vals=[[0,0] for _ in range(8)]
    for x in map(int,a):
        y=n-x;i=(x%4)//2;j=(y%4)//2
        assert j==(i^(n%4==0))
        for ix,den in ((i,x*x),(2+j,y*y),(4+2*i+j,(x*y)**2)):
            vals[ix][0]+=scale//den;vals[ix][1]+=-(-scale//den)
    return vals
def run():
    prev=read(B19/'t4.json');old18=read(B18/'t4_fibres.json')['segments']
    archive={(r['E'],r['d'],r['A']):r for r in prev['rows']}
    rows=[];lo=10081
    for n in range(10,20):
        E0=math.factorial(n);gap=(n-1)*(n-2);g=gap//2
        sizes=[(A,A*math.ceil(ends(c*iv.ln(I(E0))**2/A)[1])) for A,c in ((840,8),(2310,32))]
        ps=history.primes(math.isqrt(E0+max(SHIFTS)+10));wmax=max(w for _,w in sizes)
        def factors(d):
            src=old18 if n<18 else prev['segments18'] if n==18 else {}
            key=f'{n}-{d}'
            if key in src:return src[key]['first'],unpack(src[key])
            start=lo+(gap if d else 0);x=E0+d-start-wmax+2
            return x,segment(x,E0+d+10-start,ps)[0]
        lower=segment(lo,lo+wmax+gap-2,ps)[0] if n==19 else unpack((old18 if n<18 else prev['segments18'])['lower'])
        first0,old=factors(0)
        for d in SHIFTS:
            xmin=E0+d-lo-wmax+2;size=(wmax-gap+10)//2
            placements={}
            truth=None
            for A,width in sizes:
             for E in range(E0,E0+12,2):
                a=lo+np.arange(0,width+gap,2,dtype=np.int64);mid=a[g:-g]
                y=history.root(E+d-int(mid[0]),3)
                if y not in placements:placements[y]=make_placements(xmin,size,d,y,ps)
                head,*offers=[v[(E+d-mid-xmin)//2] for v in placements[y]]
                # Only the old sheet and the visible lower arm enter either bank.
                oldsp=old[2][(E-a[:-g]-first0)//2];left=lower[2][:len(a)]==1
                held=left[g:-g]&(oldsp[g:]==1)
                rel=left[g:-g]&(oldsp[g:]!=1)&(np.gcd(E-mid,d)==1)
                caps=[]
                for w,r in TILES:
                    terms=[bucket(mid,bank,head,offers,w,r) for bank in (held,rel)]
                    joint=[sum(q[-1][j][2] for q in terms) for j in range(3)]
                    caps.append(dict(tile=w,residue=r,terms=terms,joint=joint))
                # Independent validation starts here.
                if truth is None:truth=factors(d)
                first1,new=truth; ix=(E+d-a[g:]-first1)//2;newsp=new[2][ix]
                assert np.array_equal(offers[-1].astype(bool),(newsp[:-g]!=1)&(new[0][ix[:-g],0]>y))
                win=left[g:]&(newsp==1);ret=int((held&win[:-g]).sum());release=int((rel&win[:-g]).sum())
                O=[omc(left[:-g],oldsp),omc(left[g:],newsp)]
                assert all(b[-1][2][2]<=v for t in caps for b,v in zip(t['terms'],(ret,release)))
                h=int(held.sum());b=h-ret;j=int(win[-g:].sum())
                assert O[1][-1]==ret+release+j
                ref=archive.get((E,d,A))
                if ref:
                    assert O==ref['OMC'] and [h,b,release,j]==[ref[k] for k in ('H','B','R','J')]
                    base=next(t for t in caps if (t['tile'],t['residue'])==(240,30))
                    for bank,c0 in zip(base['terms'],([*ref['caps'][0][1:],ref['old_tail_union_caps'][0]],ref['release_caps'][0])):
                        assert [bank[1],bank[2],bank[-1][1][0],bank[-1][1][1]]==c0
                    tensor=ref['tensor']
                else:
                    before=held;after=win[:-g]
                    def ten(x,l,old,new,mask):
                        v=x[mask];l=l[mask];old=old[mask];new=new[mask]
                        key=(((((v%12*30+v%30)*16+l)*16+old)*16+new)*2+(v%4==1))*4+2*((E-v)%4==1)+((E+d-v)%4==1)
                        val,cnt=np.unique(key,return_counts=True);return [[int(a),int(b)] for a,b in zip(val,cnt)]
                    l=lower[2][:len(a)];tensor=[ten(mid,l[g:-g],oldsp[g:],newsp[:-g],mask) for mask in (before&after,before&~after,~before&after,~before&~after)]
                    tensor += [ten(a[:g],l[:g],oldsp[:g],np.full(g,15),np.ones(g,bool)),ten(a[-g:],l[-g:],np.full(g,15),newsp[-g:],np.ones(g,bool))]
                assert sum(k for col in tensor for _,k in col)==len(a)
                rows.append(dict(n=n,E=E,d=d,A=A,width=width,y=y,tiles=caps,omc=O,tensor=tensor,
                    middle=[ret,b,release],crossings=[int((left[:g]&(oldsp[:g]==1)).sum()),j],
                    chiral=chiralmass(a[g:][win],E+d)))
        print('factorial',n,flush=True)
    return dict(rows=rows,ladder=prev['inherited_ladders']+[prev['ladder18'],ladder(math.factorial(19)+2,[5,7,11,13])])
if __name__=='__main__':save('t4.json',run())
